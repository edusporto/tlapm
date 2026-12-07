(* Printing obligations as Lean 4 theorems.

A copy of the Isabelle printer (isabelle.ml) for the Lean library of
lean-tla (`LeanTLAPS`, mostly `LeanTLAPS.Logic`): values are `Val`s (`TLA.Val`,
the sets of ZFC at universe 0), formulas are `Prop`s, and TLA+ notation is
scoped to `TLA`.
*)
open Ext
open Property

open Format
open Fmtutil

open Expr.T
open Expr.Subst
open Proof.T

module B = Builtin
module SS = Set.Make (String)

type ctx = int Ctx.ctx
let dot: ctx = Ctx.dot
let bump: ctx -> ctx = Ctx.bump
let length: ctx -> int = Ctx.length

(* Diverges from Isabelle: Lean separates formulas from values, so every
   expression is printed for one of the two, and `holds e` (a value used as
   a formula) or `toVal p` (a formula used as a value) is inserted where the
   expression is of the other kind. *)
type mode = Val | Prop

exception Unsupported of string

(* Diverges from Isabelle: the constructs LeanTLAPS lacks are collected
   rather than raised, so that an obligation that is not printed names all
   of them. *)
let missing = ref SS.empty
let failwith_unsupp op = missing := SS.add op !missing

(* The module the printed theorems import: the whole library, so that its tactics are available. *)
let library = "LeanTLAPS"


(* Names *)

(* The identifier-like tokens of Lean, Mathlib and LeanTLAPS: a name
   that is one of them is printed between guillemets. *)
let lean_tokens = SS.of_list [
  "CASE"; "CHOOSE"; "EXCEPT"; "OTHER"; "PiType"; "Prop"; "Sort"; "StateRefT";
  "Type"; "abbrev"; "add_aesop_rules"; "add_decl_doc"; "alias";
  "assert_not_exists"; "assert_not_imported"; "assumeInstancesCommuteDummy";
  "at"; "attribute"; "aux_def"; "axiom"; "bif"; "binder_predicate"; "break";
  "builtin_cbv_simproc"; "builtin_cbv_simproc_decl"; "builtin_dsimproc";
  "builtin_dsimproc_decl"; "builtin_grind_propagator"; "builtin_initialize";
  "builtin_simproc"; "builtin_simproc_decl"; "by"; "by_elab"; "calc"; "catch";
  "cbv_eval"; "cbv_simproc"; "cbv_simproc_decl"; "class"; "coinductive";
  "coinductive_fixpoint"; "continue"; "dbg_trace"; "declare_aesop_rule_sets";
  "declare_bitwise_int_theorems"; "declare_bitwise_uint_theorems";
  "declare_command_config_elab"; "declare_command_config_elab_legacy";
  "declare_config_elab"; "declare_config_elab_legacy";
  "declare_core_config_elab"; "declare_eval_bin"; "declare_eval_bin_bitwise";
  "declare_eval_bin_bool_pred"; "declare_int_theorems";
  "declare_simp_like_tactic"; "declare_sint_simprocs"; "declare_syntax_cat";
  "declare_term_config_elab"; "declare_uint_simprocs";
  "declare_uint_theorems"; "decreasing_by"; "def"; "def_eval_config_item";
  "def_wanted"; "deprecate"; "deprecated_module"; "deprecated_syntax";
  "deriving"; "do"; "docs_to_verso"; "dsimproc"; "dsimproc_decl"; "elab";
  "elab_rules"; "elab_stx_quot"; "else"; "end"; "erase_aesop_rules";
  "eval_prec"; "eval_prio"; "example"; "exists"; "export"; "extend_docs";
  "extends"; "finally"; "for"; "forall"; "from"; "fun"; "generalizing";
  "grind_annotated"; "grind_pattern"; "grind_propagator";
  "guard_min_heartbeats"; "have"; "haveI"; "haveI'"; "hiding"; "idbg"; "if";
  "import"; "in"; "include"; "include_str"; "inductive"; "inductive_fixpoint";
  "inferInstanceAs"; "infix"; "infixl"; "infixr"; "init_grind_norm";
  "init_quot"; "initialize"; "initialize_simps_projections";
  "insert_to_additive_translation"; "instance"; "instance_wanted";
  "irreducible_def"; "kerodon"; "leading_parser"; "lemma"; "let"; "letI";
  "letI'"; "let_delayed"; "let_expr"; "let_fun"; "let_impl_detail";
  "let_tmp"; "library_note"; "local"; "logNamedError"; "logNamedErrorAt";
  "logNamedWarning"; "logNamedWarningAt"; "macro"; "macro_rules"; "match";
  "match_expr"; "matches"; "max_prec"; "meta"; "mk_iff_of_inductive_prop";
  "mod_cast"; "mut"; "mutual"; "namespace"; "nat_lit"; "no_index"; "nofun";
  "nomatch"; "noncomputable"; "nonrec"; "norm_cast_add_elim"; "notation";
  "notation3"; "omit"; "opaque"; "open"; "partial"; "partial_fixpoint";
  "postfix"; "prefix"; "private"; "proof_wanted"; "protected"; "public";
  "recommended_spelling"; "register_builtin_option";
  "register_error_explanation"; "register_grind_attr"; "register_hint";
  "register_label_attr"; "register_linter_set"; "register_option";
  "register_parser_alias"; "register_simp_attr"; "register_sym_dsimp";
  "register_sym_simp"; "register_sym_simp_attr"; "register_tactic_tag";
  "renaming"; "repeat"; "reprove"; "return"; "run_cmd"; "run_elab";
  "run_meta"; "says"; "scoped"; "seal"; "sealed_model"; "section";
  "set_library_suggestions"; "set_option"; "show"; "show_panel_widgets";
  "show_term"; "show_term_elab"; "simproc"; "simproc_decl"; "sorry";
  "stacks"; "structure"; "sudo"; "suffices"; "syntax"; "tactic_alt";
  "tactic_extension"; "tactic_name"; "tactic_tag"; "termination_by";
  "test_extern"; "then"; "theorem"; "theorem_wanted"; "throwError";
  "throwErrorAt"; "throwNamedError"; "throwNamedErrorAt"; "to";
  "to_additive_name_hint"; "to_dual_insert_cast"; "to_dual_insert_cast_fun";
  "to_dual_name_hint"; "trailing_parser"; "try"; "unif_hint"; "universe";
  "unless"; "unlock_limits"; "unsafe"; "unseal"; "unset_option"; "until";
  "using"; "variable"; "variables"; "whatsnew"; "where"; "while"; "with";
  "with_annotate_term"; "with_weak_namespace"; "without_expected_type";
]

(* The names the printer writes unqualified, which a bound name must not
   shadow: such a name is renamed as `pickle` would. *)
let emitted = SS.of_list [
  "holds"; "toVal"; "leq"; "geq"; "TRUE"; "FALSE"; "BOOLEAN"; "SUBSET";
  "UNION"; "DOMAIN"; "Infinity"; "True"; "False"; "Val"; "TLA";
]

(* Diverges from Isabelle: the kind that coalescing prefixes to a name
   (`CONSTANT_x_`) is dropped, and a primed variable `x#prime` is `x'`. *)
let kind_re =
  Str.regexp "^\\(CONSTANT\\|STATE\\|ACTION\\|TEMPORAL\\|Unknown\\|VARIABLE\\)_\\(.+\\)_$"

let rename id =
  let (id, prime) =
    if Filename.check_suffix id "#prime"
    then (Filename.chop_suffix id "#prime", "'")
    else (id, "")
  in
  let id =
    if Str.string_match kind_re id 0 then Str.matched_group 2 id else id
  in
  let id = id ^ prime in
  if SS.mem id emitted then "a_" ^ id ^ "a" else id

let is_plain s =
  s <> ""
  && (match s.[0] with 'a'..'z' | 'A'..'Z' -> true | _ -> false)
  && String.for_all
       (function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true
               | _ -> false) s

(* Lean accepts any name between guillemets, keywords included. *)
let quote s =
  if is_plain s && not (SS.mem s lean_tokens) then s else "«" ^ s ^ "»"

(* The arity of each operator in the context, by position, so that an
   opaque constant applied to an operator gets the right type. *)
let arities : (int, int) Hashtbl.t = Hashtbl.create 16

let adj ?(arity=0) cx v =
  Hashtbl.replace arities (Ctx.length cx) arity;
  let cx = Ctx.push cx (rename v.core) in
  (cx, quote (Ctx.string_of_ident (Ctx.front cx)))

let shape_arity = function Shape_expr -> 0 | Shape_op n -> n

let arg_arity cx e = match e.core with
  | Ix n -> Option.default 0 (Hashtbl.find_opt arities (Ctx.length cx - n))
  | Lambda (vs, _) -> List.length vs
  | _ -> 0

let rec adjs cx = function
  | [] -> (cx, [])
  | v :: vs ->
      let (cx, v) = adj cx v in
      let (cx, vs) = adjs cx vs in
      (cx, v :: vs)

(* The positions in the context that the obligation mentions, so that a
   definition it does not mention gets no binder. *)
module IS = Set.Make (Int)
let used = ref IS.empty

let lookup_id cx n =
  assert (n > 0 && n <= Ctx.length cx) ;
  used := IS.add (Ctx.length cx - n) !used;
  let id = quote (Ctx.string_of_ident (fst (Ctx.index cx n))) in
  id

let crypthash (cx: ctx) e =
  let s =
    let b = Buffer.create 10 in
    let fmt = Format.formatter_of_buffer b in
    Expr.Fmt.pp_print_expr (Deque.empty, cx) fmt e ;
    Format.pp_print_flush fmt () ;
    Buffer.contents b
  in
  "hash'" ^ Digest.to_hex (Digest.string s)

(* Diverges from Isabelle: an opaque constant (a primed variable, a
   coalesced subformula) is a free variable in Isabelle, while a Lean
   theorem must bind it, so the printer collects them with their arities. *)
let opaques : (string * int list) list ref = ref []

let opaque id args =
  let id = quote (rename id) in
  if not (List.mem_assoc id !opaques) then
    opaques := (id, args) :: !opaques;
  id


(* Types *)

let print_arity ff n =
  for _i = 1 to n do fprintf ff "Val → "; done;
  fprintf ff "Val"

let print_shape ff shp =
  match shp with
  | Shape_expr -> print_arity ff 0
  | Shape_op n -> print_arity ff n

let print_param_shape ff shp =
  match shp with
  | Shape_expr -> print_arity ff 0
  | Shape_op n -> fprintf ff "(%a)" print_arity n

let print_defn_type ff df =
  match df.core with
  | Operator (_, { core = Lambda (vs, _) }) ->
      List.iter (fun (_, shp) -> fprintf ff "%a → " print_param_shape shp) vs;
      print_arity ff 0
  | Recursive (_, shp) -> print_shape ff shp
  | _ -> print_arity ff 0


(* Expressions *)

type fmt = Atm of (formatter -> unit) | Big of (formatter -> unit)

let unsupp op = failwith_unsupp op; Atm (fun _ -> ())

let pp_print_fmt ff = function
  | Atm f -> f ff
  | Big f -> fprintf ff "(%t)" f

let coerce md native ff pp =
  match md, native with
  | Prop, Val -> fprintf ff "(holds %t)" pp
  | Val, Prop -> fprintf ff "(toVal %t)" pp
  | _ -> pp ff

let coerce_fmt md native fu =
  match md, native with
  | Prop, Val -> Atm (fun ff -> fprintf ff "(holds %a)" pp_print_fmt fu)
  | Val, Prop -> Atm (fun ff -> fprintf ff "(toVal %a)" pp_print_fmt fu)
  | _ -> fu


let rec pp_apply md cx ff op args = match op.core with
  | Ix n ->
     let id = lookup_id cx n in
     coerce md Val ff begin fun ff ->
       match args with
       | [] -> fprintf ff "%s" id
       | _ -> fprintf ff "(%s %a)" id (pp_print_args cx) args
     end
  | Opaque id ->
     let id = opaque id (List.map (arg_arity cx) args) in
     coerce md Val ff begin fun ff ->
       match args with
       | [] -> fprintf ff "%s" id
       | _ -> fprintf ff "(%s %a)" id (pp_print_args cx) args
     end
  | Internal b -> begin
      let atomic native op =
        coerce md native ff (fun ff -> fprintf ff "%s" op)
      and unary native am op e =
        coerce md native ff (fun ff ->
          fprintf ff "(%s %a)"
            op
            (pp_print_expr am cx) e)
      and binary native am op e f =
        coerce md native ff (fun ff ->
          fprintf ff "(%a %s %a)"
            (pp_print_expr am cx) e
            op
            (pp_print_expr am cx) f)
      and nonfix native op args =
        coerce md native ff (fun ff ->
          fprintf ff "(%s %a)"
            op
            (pp_print_args cx) args)
      in
      match b, args with
        (* Logic operators *)
        | B.TRUE, [] -> if md = Prop then atomic Prop "True" else atomic Val "TRUE"
        | B.FALSE, [] -> if md = Prop then atomic Prop "False" else atomic Val "FALSE"
        | B.Implies, [e ; f] -> binary Prop Prop "→" e f
        | B.Equiv, [e ; f] -> binary Prop Prop "↔" e f
        | B.Conj, [e ; f] -> binary Prop Prop "∧" e f
        | B.Disj, [e ; f] -> binary Prop Prop "∨" e f
        | B.Neg, [e] -> unary Prop Prop "¬" e
        | B.Eq, [e ; f] -> binary Prop Val "=" e f
        | B.Neq, [e ; f] -> binary Prop Val "≠" e f
        (* Function operators *)
        | B.DOMAIN, [e] -> unary Val Val "DOMAIN" e
        (* Set operators *)
        | B.STRING, [] -> failwith_unsupp "STRING"
        | B.BOOLEAN, [] -> atomic Val "BOOLEAN"
        (* Set theory operators *)
        | B.SUBSET, [e] -> unary Val Val "SUBSET" e
        | B.UNION, [e] -> unary Val Val "UNION" e
        | B.Subseteq, [e ; f] -> binary Prop Val "⊆" e f
        | B.Mem, [e ; f] -> binary Prop Val "∈" e f
        | B.Notmem, [e ; f] -> binary Prop Val "∉" e f
        | B.Setminus, [e ; f] -> binary Val Val "\\" e f
        | B.Cap, [e ; f] -> binary Val Val "∩" e f
        | B.Cup, [e ; f] -> binary Val Val "∪" e f
        (* Modal operators *)
        | (B.Prime | B.StrongPrime), [e] -> assert false
         (* prime handling was moved from the backends and TLAPM to action frontends *)
        | B.Leadsto, [e; f] -> failwith_unsupp "Leadsto"
        | B.ENABLED, [e] -> failwith_unsupp "ENABLED"
        | B.UNCHANGED, [e] -> assert false
            (* UNCHANGED is now handled by the action front-end *)
        | B.Cdot, [e ; f] -> failwith_unsupp "\\cdot"
        | B.Actplus, [e ; f] -> failwith_unsupp "-+->"
        | B.Box _, [e] -> failwith_unsupp "[]"
        | B.Diamond, [e] -> failwith_unsupp "<>"
        (* Arithmetic operators *)
        | B.Nat, [] -> atomic Val "TLA.Nat"
        | B.Int, [] -> atomic Val "TLA.Int"
        | B.Real, [] -> atomic Val "TLA.Real"
        | B.Plus, [e ; f] -> binary Val Val "+" e f
        | B.Minus, [e ; f] -> binary Val Val "-" e f
        | B.Uminus, [e] -> unary Val Val "-" e
        | B.Times, [e ; f] -> binary Val Val "*" e f
        | B.Ratio, [e ; f] -> binary Val Val "/" e f
        | B.Quotient, [e ; f] -> binary Val Val "÷" e f
        | B.Remainder, [e ; f] -> binary Val Val "%" e f
        | B.Exp, [e ; f] -> failwith_unsupp "^"
        | B.Infinity, [] -> atomic Val "Infinity"
        (* `leq` and `geq` are values; their notation is for formulas. *)
        | B.Lteq, [e ; f] ->
            if md = Prop then binary Prop Val "≤ₜ" e f
            else nonfix Val "leq" [e ; f]
        | B.Lt, [e ; f] -> binary Prop Val "<ₜ" e f
        | B.Gteq, [e ; f] ->
            if md = Prop then binary Prop Val "≥ₜ" e f
            else nonfix Val "geq" [e ; f]
        | B.Gt, [e ; f] -> binary Prop Val ">ₜ" e f
        | B.Range, [e ; f] -> binary Val Val ".." e f
        (* Sequence operators *)
        | B.Seq, [e] -> failwith_unsupp "Seq"
        | B.Len, [e] -> failwith_unsupp "Len"
        | B.BSeq, [e] -> failwith_unsupp "BSeq"
        | B.Cat, [e ; f] -> failwith_unsupp "\\o"
        | B.Append, [e ; f] -> failwith_unsupp "Append"
        | B.Head, [e] -> failwith_unsupp "Head"
        | B.Tail, [e] -> failwith_unsupp "Tail"
        | B.SubSeq, [e ; m ; n] -> failwith_unsupp "SubSeq"
        | B.SelectSeq, [e ; f] -> failwith_unsupp "SelectSeq"
        (* TLC operators *)
        | B.OneArg, [e ; f] -> binary Val Val ":>" e f
        | B.Extend, [e ; f] -> binary Val Val "@@" e f
        | B.Print, [e ; v] -> failwith_unsupp "Print"
        | B.PrintT, [e] -> failwith_unsupp "PrintT"
        | B.Assert, [e ; o] -> failwith_unsupp "Assert"
        | B.JavaTime, [] -> failwith_unsupp "JavaTime"
        | B.TLCGet, [i] -> failwith_unsupp "TLCGet"
        | B.TLCSet, [i ; v] -> failwith_unsupp "TLCSet"
        | B.Permutations, [s] -> failwith_unsupp "Permutations"
        | B.SortSeq, [s ; o] -> failwith_unsupp "SortSeq"
        | B.RandomElement, [s] -> failwith_unsupp "RandomElement"
        | B.Any, [] -> failwith_unsupp "Any"
        | B.ToString, [v] -> failwith_unsupp "ToString"
        (* Internal operators *)
        | B.Unprimable, [e] ->
            pp_print_expr md cx ff e
        | B.Irregular, [e] ->
            let id = opaque (crypthash cx e) [] in
            atomic Val id
        | _ ->
            Util.eprintf ~at:op "lean.ml: arity mismatch@\n%a"
                         (Expr.Fmt.pp_print_expr (Deque.empty, cx))
                         (Tuple (op :: args) @@ op) ;
            failwith "Backend.Lean.pp_apply"
    end
  | Lambda (vs, e) ->
     coerce md Val ff begin fun ff ->
       fprintf ff "((%a) %a)" (pp_print_lambda cx) (vs, e) (pp_print_args cx) args
     end
  | _ -> assert false

and pp_print_args cx ff args =
  pp_print_delimited ~sep:(fun ff () -> pp_print_string ff " ")
    (pp_print_expr Val cx) ff args

(* Diverges from Isabelle: the parameters are typed. *)
and pp_print_lambda cx ff (vs, e) =
  let rec spin l cx =
    match l with
    | [] -> fprintf ff "=> %a" (pp_print_expr Val cx) e;
    | (v, shp) :: vs ->
       let (ecx, v) = adj ~arity:(shape_arity shp) cx v in
       fprintf ff "(%s : %a) " v print_shape shp;
       spin vs ecx;
  in
  fprintf ff "fun ";
  spin vs cx;

and fmt_expr md cx e = match e.core with
  | Lambda (vs, b) ->
      coerce_fmt md Val (Big (fun ff -> pp_print_lambda cx ff (vs, b)))
  | ( Ix _ | Internal _ | Opaque _ ) ->
      Atm (fun ff -> pp_apply md cx ff e [])
  | Apply (op, args) ->
      Atm (fun ff -> pp_apply md cx ff op args)
  | Bang _ ->
      failwith "Backend.Lean.module"
  | Sequent sq ->
      coerce_fmt md Prop
        (Big (fun ff -> ignore (pp_print_sequent_inner cx ff sq)))
  | With (e, _) ->
      fmt_expr md cx e
  | Let _ -> (unsupp "LET")
  | List (Refs, []) ->
      fmt_expr md cx (Internal Builtin.TRUE @@ e)
  | List (Refs, [e]) ->
      fmt_expr md cx e
  | List (q, es) ->
      let rep = match q with
        | And | Refs -> " ∧ "
        | Or -> " ∨ "
      in
      coerce_fmt md Prop (Big (fun ff ->
                fprintf ff "%a"
                  (pp_print_delimited
                     ~sep:(fun ff () -> pp_print_string ff rep)
                     (pp_print_expr Prop cx)) es))
  | If (e, f, g) ->
      Big (fun ff ->
                fprintf ff "if %a then %a else %a"
                  (pp_print_expr Prop cx) e
                  (pp_print_expr md cx) f
                  (pp_print_expr md cx) g)
  | Quant (q, [], e) ->
      fmt_expr md cx e
  | Quant (q, (_, _, bdom as b) :: bs, e) ->
      let e = match bs with
        | [] -> e
        | (v, k, Ditto) :: bs ->
            let (_, bs) = app_bounds (shift 1) ((v, k, bdom) :: bs) in
            Quant (q, bs, e) @@ e
        | bs ->
            let (_, bs) = app_bounds (shift 1) bs in
            Quant (q, bs, e) @@ e
      in
      let rep = match q with
        | Forall -> "∀"
        | Exists -> "∃"
      in begin
        match b with
          | (v, _, No_domain) ->
              let (ecx, v) = adj cx v in
              coerce_fmt md Prop (Big (fun ff ->
                        fprintf ff "%s %s : Val, %a"
                          rep v (pp_print_expr Prop ecx) e))
          | (v, _, Domain d) ->
              let (ecx, v) = adj cx v in
              coerce_fmt md Prop (Big (fun ff ->
                        fprintf ff
                          "%s %s ∈ %a, %a"
                          rep
                          v
                          (pp_print_expr Val cx) d
                          (pp_print_expr Prop ecx) e))
          | _ ->
              assert false
      end
  | Tquant (q, vs, e) ->
      let rep = match q with
        | Forall -> "\\AA"
        | Exists -> "\\EE"
      in
      (unsupp rep)

  | Choose (v, None, e) ->
      let (ecx, v) = adj cx v in
      coerce_fmt md Val (Big begin fun ff ->
        fprintf ff
          "CHOOSE %s : %a"
          v (pp_print_expr Prop ecx) e
      end)
  | Choose (v, Some dom, e) ->
      let (ecx, v) = adj cx v in
      coerce_fmt md Val (Big begin fun ff ->
        fprintf ff
          "CHOOSE %s ∈ %a : %a"
          v (pp_print_expr Val cx) dom
          (pp_print_expr Prop ecx) e
      end)
  | SetSt (v, dom, e) ->
      let (ecx, v) = adj cx v in
      coerce_fmt md Val (Atm (fun ff ->
                fprintf ff "{%s ∈ %a : %a}"
                  v (pp_print_expr Val cx) dom
                  (pp_print_expr Prop ecx) e))
  | SetOf (e, [(_, _, Domain dom) as b]) ->
      let (ecx, (v, _, _)) = extend_bound cx b in
      coerce_fmt md Val (Atm (fun ff ->
                fprintf ff "{%a : %s ∈ %a}"
                  (pp_print_expr Val ecx) e
                  v (pp_print_expr Val cx) dom))
  (* Diverges from Isabelle, which leaves it unsupported: printed as
     written, `{e : x ∈ S, y ∈ T}`, which LeanTLAPS's notation defines as
     Specifying Systems does (§16.1.6). *)
  | SetOf (body, (_ :: _ :: _ as bs)) ->
      (match bound_domains bs with
       | None -> unsupp "SetOf (multiple declared constants)"
       | Some ds ->
           let (ecx, vs) = extend_bounds cx bs in
           coerce_fmt md Val (Atm (fun ff ->
                     fprintf ff "{%a : %a}"
                       (pp_print_expr Val ecx) body
                       (pp_print_bounds cx) (List.combine vs ds))))
  | SetOf _ -> assert false
  (* Diverges from Isabelle: enumerated sets are typed, since Lean infers
     the type of `{a, b}` from the context only. *)
  | SetEnum [] ->
      coerce_fmt md Val (Atm (fun ff -> fprintf ff "(∅ : Val)"))
  | SetEnum es ->
      coerce_fmt md Val (Atm (fun ff ->
                fprintf ff "({%a} : Val)"
                  (pp_print_delimited (pp_print_expr Val cx)) es))
  | Fcn ([(_, _, Domain dom) as b], e) ->
      let (ecx, (v, _, _)) = extend_bound cx b in
      coerce_fmt md Val (Atm (fun ff ->
                fprintf ff "[%s ∈ %a ↦ %a]"
                  v (pp_print_expr Val cx) dom
                  (pp_print_expr Val ecx) e))
  (* Diverges from Isabelle, which leaves it unsupported: printed as
     written, `[x ∈ S, y ∈ T ↦ e]`, which LeanTLAPS's notation defines as
     Specifying Systems does (§16.1.7). *)
  | Fcn ((_ :: _ :: _ as bs), body) ->
      (match bound_domains bs with
       | None -> unsupp "function (multiple declared constants)"
       | Some ds ->
           let (ecx, vs) = extend_bounds cx bs in
           coerce_fmt md Val (Atm (fun ff ->
                     fprintf ff "[%a ↦ %a]"
                       (pp_print_bounds cx) (List.combine vs ds)
                       (pp_print_expr Val ecx) body)))
  | Fcn _ ->
    (unsupp
        "function (multiple declared constants)")
  | FcnApp (f, [e]) ->
      coerce_fmt md Val (Atm begin
        fun ff ->
          fprintf ff "%a[%a]"
            (pp_print_expr Val cx) f
            (pp_print_expr Val cx) e
      end)
  (* Diverges from Isabelle, which leaves it unsupported: printed as
     written, `f[a, b]`, which LeanTLAPS's notation defines as `f[⟪a, b⟫]`,
     as Specifying Systems does (§16.1.7). *)
  | FcnApp (f, es) ->
      coerce_fmt md Val (Atm begin
        fun ff ->
          fprintf ff "%a[%a]"
            (pp_print_expr Val cx) f
            (pp_print_delimited (pp_print_expr Val cx)) es
      end)
  | Arrow (a, b) ->
      coerce_fmt md Val (Atm (fun ff ->
                fprintf ff "[%a → %a]"
                  (pp_print_expr Val cx) a
                  (pp_print_expr Val cx) b))
  | Rect fs -> (unsupp "record set")
  | Record fs -> (unsupp "record")
  | Except (f, []) ->
      fmt_expr md cx f
  | Except (_, xs) when List.exists (fun (tr, _) ->
        List.exists (function Except_dot _ -> true | _ -> false) tr) xs ->
      (unsupp "record update")
  | Except (_, xs) when List.exists (fun (tr, _) -> tr = []) xs ->
      assert false
  (* Several updates and paths are printed as written,
     `[f EXCEPT ![a][b] = v, ![c] = w]`, which LeanTLAPS's notation defines
     as Specifying Systems does (§16.1.7). *)
  | Except (f, xs) ->
      let pp_index i ff = function
        | Except_apply a ->
            fprintf ff (if i = 0 then "![%a]" else "[%a]") (pp_print_expr Val cx) a
        | Except_dot _ -> assert false
      in
      let pp_update ff (tr, v) =
        List.iteri (fun i x -> pp_index i ff x) tr ;
        fprintf ff " = %a" (pp_print_expr Val cx) v
      in
      coerce_fmt md Val (Atm (fun ff ->
                fprintf ff "[%a EXCEPT %a]"
                  (pp_print_expr Val cx) f
                  (pp_print_delimited pp_update) xs))
  | Dot (re, f) -> (unsupp "record field")
  | Tuple es ->
      coerce_fmt md Val (Atm (fun ff ->
                fprintf ff "⟪%a⟫"
                  (pp_print_delimited (pp_print_expr Val cx)) es))
  | Product es ->
      coerce_fmt md Val (Big (fun ff ->
                pp_print_delimited
                  ~sep:(fun ff () -> pp_print_string ff " ×ₜ ")
                  (pp_print_expr Val cx) ff es))
  | Sub _ | Tsub _ | Fair _ -> (unsupp "temporal operator")
  | Case (arms, oth) ->
      coerce_fmt md Val (Big begin fun ff ->
        let pp_arm ff (p, e) =
          fprintf ff "%a → %a" (pp_print_expr Prop cx) p (pp_print_expr Val cx) e
        in
        fprintf ff "CASE %a"
          (pp_print_delimited ~sep:(fun ff () -> pp_print_string ff " □ ") pp_arm)
          arms;
        match oth with
        | None -> ()
        | Some o -> fprintf ff " □ OTHER → %a" (pp_print_expr Val cx) o
      end)
  | String s -> (unsupp "strings")
  (* Diverges from Isabelle: numerals are Lean literals. *)
  | Num (m, "") ->
      coerce_fmt md Val (Atm (fun ff -> fprintf ff "(%s : Val)" m))
  | Num (m, n) ->
      coerce_fmt md Val (Atm (fun ff -> fprintf ff "(%s.%s : Val)" m n))
  | At _ ->
      Errors.bug ~at:e "Backend.Lean: @"
  | Parens (e, _) ->
      fmt_expr md cx e
  | QuantTuply _
  | ChooseTuply _
  | SetStTuply _
  | SetOfTuply _
  | FcnTuply _ -> assert false

(* The domains of several bound constants, with `x, y \in S` spelled out
   as `x \in S, y \in S`, as Specifying Systems defines it; `None` if one
   has no domain. *)
and bound_domains bs =
  let rec go prev = function
    | [] -> Some []
    | (_, _, Domain d) :: bs -> Option.map (fun ds -> d :: ds) (go (Some d) bs)
    | (_, _, Ditto) :: bs ->
        (match prev with
         | Some d -> Option.map (fun ds -> d :: ds) (go prev bs)
         | None -> None)
    | (_, _, No_domain) :: _ -> None
  in
  go None bs

(* Adds several bound constants to the context, in order, and returns their
   names. *)
and extend_bounds cx bs =
  List.fold_left (fun (cx, vs) b ->
      let (cx, (v, _, _)) = extend_bound cx b in
      (cx, vs @ [v])) (cx, []) bs

(* `x ∈ S, y ∈ T`; the domains lie outside the scope of every bound
   constant, so they are printed in the outer context. *)
and pp_print_bounds cx ff vds =
  pp_print_delimited (fun ff (v, d) ->
      fprintf ff "%s ∈ %a" v (pp_print_expr Val cx) d) ff vds

and extend_bound cx (v, kn, dom) =
  let (cx, v) = adj cx v in
  (cx, (v, kn, dom))

and pp_print_expr md cx ff e =
  pp_open_hbox ff () ;
  pp_print_fmt ff (fmt_expr md cx e) ;
  pp_close_box ff ()

(* The hypotheses of the obligation, as the theorem's binders. *)
and pp_print_sequent_outer cx ff sq = match Deque.front sq.context with
  | None ->
      fprintf ff " :@,%a" (pp_print_expr Prop cx) sq.active ;
      cx
  | Some (h, hs) -> begin
      match h.core with
        | Flex nm ->
            let (ncx, nm) = adj cx nm in
            fprintf ff "@,(%s : Val)" nm ;
            pp_print_sequent_outer ncx ff { sq with context = hs }
        | Fresh (nm, _, _, Bounded (b, Visible)) ->
            let (ncx, nm) = adj cx nm in
            fprintf ff "@,(%s : Val) (%s_in : %s ∈ %a)"
              nm nm nm (pp_print_expr Val cx) b ;
            pp_print_sequent_outer ncx ff { sq with context = hs }
        | Fresh (nm, shp, _, _) ->
            let (ncx, nm) = adj ~arity:(shape_arity shp) cx nm in
            fprintf ff "@,(%s : %a)" nm print_shape shp ;
            pp_print_sequent_outer ncx ff { sq with context = hs }
        | Fact (e, Visible, _) ->
            let ncx = Ctx.bump cx in
            let outer = !missing in
            missing := SS.empty;
            let null = make_formatter (fun _ _ _ -> ()) (fun () -> ()) in
            pp_print_expr Prop cx null e;
            let here = !missing in
            missing := outer;
            if SS.is_empty here then
              fprintf ff "@,(v'%d : %a)"
                (Ctx.length cx) (pp_print_expr Prop cx) e
            else
              fprintf ff "@,/- omitted assumption: %s -/"
                (String.concat ", " (SS.elements here));
            pp_print_sequent_outer ncx ff { sq with context = hs }
        | Fact (_, _, _) ->
            let ncx = Ctx.bump cx in
            pp_print_sequent_outer ncx ff { sq with context = hs }
        (* Diverges from Isabelle: a definition that was not expanded is
           bound, since Isabelle's free variable would be an error. *)
        | Defn ({ core = Operator (nm, _) | Instance (nm, _)
                         | Recursive (nm, _) } as df,
                _, _, _) ->
            let arity = match df.core with
              | Operator (_, { core = Lambda (vs, _) }) -> List.length vs
              | Recursive (_, shp) -> shape_arity shp
              | _ -> 0
            in
            let (ncx, id) = adj ~arity cx nm in
            if IS.mem (Ctx.length cx) !used then
              fprintf ff "@,(%s : %a) /- definition, not expanded -/"
                id print_defn_type df ;
            pp_print_sequent_outer ncx ff { sq with context = hs }
        (* Diverges from Isabelle, which stops printing here. *)
        | Defn ({ core = Bpragma (nm, _, _) }, _, _, _) ->
            let (ncx, _) = adj cx nm in
            pp_print_sequent_outer ncx ff { sq with context = hs }
        | FreshTuply _ -> assert false  (* unexpected case *)
    end

and pp_print_sequent_inner cx ff sq = match Deque.front sq.context with
  | None ->
      pp_print_expr Prop cx ff sq.active ;
      cx
  | Some (h, hs) -> begin
      match h.core with
        | Flex nm ->
            let (ncx, nm) = adj cx nm in
            fprintf ff "∀ %s : Val, " nm ;
            pp_print_sequent_inner ncx ff { sq with context = hs }
        | Fresh (nm, _, _, Bounded (b, Visible)) ->
            let (ncx, nm) = adj cx nm in
            fprintf ff "∀ %s : Val, %s ∈ %a → "
              nm nm (pp_print_expr Val cx) b;
            pp_print_sequent_inner ncx ff { sq with context = hs }
        | Fresh (nm, shp, _, _) ->
            let (ncx, nm) = adj ~arity:(shape_arity shp) cx nm in
            fprintf ff "∀ %s : %a, " nm print_shape shp;
            pp_print_sequent_inner ncx ff { sq with context = hs }
        | Fact (e, Visible, _) ->
            let ncx = Ctx.bump cx in
            fprintf ff "%a → " (pp_print_expr Prop cx) e ;
            pp_print_sequent_inner ncx ff { sq with context = hs }
        | Fact (_, _, _) ->
            let ncx = Ctx.bump cx in
            pp_print_sequent_inner ncx ff { sq with context = hs }
        | Defn (df, _, _, _) -> failwith_unsupp "inner definition"; cx
        | FreshTuply _ -> assert false  (* unexpected case *)
    end


(* Files *)

(* One Lean file per module, built in a buffer: the line on which each
   obligation starts and ends maps Lean's messages back to obligations. *)
type file = {
  modname : string;
  buf : Buffer.t;
  mutable lines : int;
  mutable obs : (int * int * int) list;  (* id, first line, last line *)
}

let current : file option ref = ref None

let add f s =
  Buffer.add_string f.buf s;
  String.iter (fun c -> if c = '\n' then f.lines <- f.lines + 1) s

let lean_header modname =
  String.concat "\n" [
    "-- automatically generated by tlapm from module " ^ modname
    ^ " -- do not edit manually";
    "import " ^ library;
    "";
    "open TLA";
    "open scoped Classical";
    "";
    "";
  ]

let lean_init modname =
  let f = { modname; buf = Buffer.create 4096; lines = 1; obs = [] } in
  add f (lean_header modname);
  current := Some f

let theorem ob =
  let sq = ob.obl.core in
  let null = make_formatter (fun _ _ _ -> ()) (fun () -> ()) in
  opaques := [];
  Hashtbl.reset arities;
  used := IS.empty;
  missing := SS.empty;
  ignore (pp_print_sequent_outer Ctx.dot null sq);
  if not (SS.is_empty !missing) then
    raise (Unsupported (String.concat ", " (SS.elements !missing)));
  let b = Buffer.create 1024 in
  let ff = formatter_of_buffer b in
  pp_set_margin ff max_int;
  pp_open_vbox ff 4;
  fprintf ff "theorem ob'%d" (Option.get ob.id);
  let print_args ff args =
    List.iter (fun k -> fprintf ff "%a → " print_param_shape
                  (if k = 0 then Shape_expr else Shape_op k)) args;
    print_arity ff 0
  in
  List.iter (fun (id, args) -> fprintf ff "@,(%s : %a)" id print_args args)
    (List.rev !opaques);
  ignore (pp_print_sequent_outer Ctx.dot ff sq);
  fprintf ff " := by";
  pp_close_box ff ();
  fprintf ff "@\n  %s@\n" !Params.lean_tactic;
  pp_print_flush ff ();
  Buffer.contents b

let lean_comment ob msg =
  let f = Option.get !current in
  add f (Printf.sprintf "-- ob'%d: %s\n\n" (Option.get ob.id) msg)

let lean_write ob =
  let f = Option.get !current in
  let obid = Option.get ob.id in
  let obfp = Option.default "no fingerprint" ob.fingerprint in
  try
    let thm = theorem ob in
    add f (Printf.sprintf "-- Generated from %s\n-- %s\n"
             (Util.location ~cap:false ob.obl) obfp);
    let first = f.lines in
    add f thm;
    f.obs <- (obid, first, f.lines - 1) :: f.obs;
    add f "\n"
  with
  | Unsupported msg | Failure msg ->
      lean_comment ob ("not printed, unsupported: " ^ msg)


(* Checking *)

let message_re =
  Str.regexp "^\\(.*\\):\\([0-9]+\\):[0-9]+: \\(error\\|warning\\)[^:]*: \\(.*\\)$"

let lean_check file =
  let project = match !Params.lean_project with
    | Some d -> d
    | None ->
        try Sys.getenv "TLAPM_LEAN_PROJECT" with Not_found ->
          failwith "--lean-check needs --lean-project or TLAPM_LEAN_PROJECT"
  in
  let file =
    if Filename.is_relative file then Filename.concat (Sys.getcwd ()) file
    else file
  in
  let f = Option.get !current in
  (* Lean stops reporting after 100 errors unless told otherwise. *)
  let cmd = Printf.sprintf "cd %s && lake env lean -DmaxErrors=0 %s 2>&1"
              (Filename.quote project) (Filename.quote file) in
  Util.printf "(* checking %S with Lean in %S *)" file project;
  let ic = Unix.open_process_in cmd in
  let errors = Hashtbl.create 16 and sorries = Hashtbl.create 16 in
  let others = ref [] in
  let owner line =
    List.find_opt (fun (_, a, b) -> a <= line && line <= b) f.obs
  in
  begin try while true do
    let l = input_line ic in
    if Str.string_match message_re l 0 then begin
      let line = int_of_string (Str.matched_group 2 l) in
      let kind = Str.matched_group 3 l in
      let msg = Str.matched_group 4 l in
      match owner line, kind with
      | Some (id, _, _), "error" ->
          if not (Hashtbl.mem errors id) then Hashtbl.add errors id msg
      | Some (id, _, _), _ when msg = "declaration uses `sorry`"
                             || msg = "declaration uses 'sorry'" ->
          Hashtbl.replace sorries id ()
      | None, "error" -> others := l :: !others
      | _ -> ()
    end
  done with End_of_file -> () end;
  ignore (Unix.close_process_in ic);
  List.iter (fun l -> Util.printf "%s" l) (List.rev !others);
  let ids = List.rev_map (fun (id, _, _) -> id) f.obs in
  let failed = List.filter (Hashtbl.mem errors) ids in
  let admitted =
    List.filter (fun id -> Hashtbl.mem sorries id && not (Hashtbl.mem errors id)) ids in
  List.iter (fun id ->
      Util.printf "(* Lean: ob'%d failed: %s *)" id (Hashtbl.find errors id))
    failed;
  Util.printf "(* Lean checked %d obligations of %s: %d proved, %d admitted \
               (sorry), %d failed *)"
    (List.length ids) f.modname
    (List.length ids - List.length failed - List.length admitted)
    (List.length admitted) (List.length failed)

let lean_finish cachefile =
  let f = Option.get !current in
  let text = Buffer.contents f.buf in
  let write file =
    let oc = open_out_bin file in
    output_string oc text;
    close_out oc
  in
  if !Params.lean_print then begin
    print_string text;
    flush stdout
  end;
  let checked = match !Params.lean_out with
    | Some file -> write file; file
    | None -> write cachefile; cachefile
  in
  if !Params.lean_check then lean_check checked;
  current := None
