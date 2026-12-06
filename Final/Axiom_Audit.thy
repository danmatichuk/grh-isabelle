(*  What a theorem rests on, beyond definitions: the axioms of the theories it is stated in, and the
    oracles of its proof.

    Axioms: Isabelle does not record which axioms a proof used (without proof terms), so the audit
    takes all axioms of the theory and of its ancestors, which is more than any theorem of the
    theory can use. Of these, the ones that are not definitions are listed: an axiom is a
    definition if the theory's table of definitions names it (definition, overloading, classes),
    or if it is the axiom of a typedef (the arities of type constructors are
    left out as well). The rest must come from the theories that are allowed to
    have axioms.

    Oracles: these are recorded with each theorem (Thm_Deps.all_oracles).
*)
theory Axiom_Audit
  imports Main
begin

ML \<open>
structure Axiom_Audit =
struct

(*the axiom of a typedef: under the premise that the set is not empty, the type is a copy of it*)
fun is_typedef_axiom t =
  (case try HOLogic.dest_Trueprop (Logic.strip_imp_concl t) of
    SOME t' => (case Term.head_of t' of Const (\<^const_name>\<open>type_definition\<close>, _) => true | _ => false)
  | NONE => false);

(*the arity of a type constructor, recorded as an axiom (of sorts, not a proposition about values)*)
fun is_arity_axiom name =
  let val b = Long_Name.base_name name
  in String.isPrefix "arity_type_" b orelse String.isSuffix "_arity" b end;

(*the axioms of the theory and of its ancestors that are not definitions: theory, name*)
fun proper_axioms thy =
  let
    val defs =
      Defs.all_specifications_of (Theory.defs_of thy)
      |> maps (fn (_, specs) => map_filter #def specs)
      |> Symtab.make_set;
    val space = Theory.axiom_space thy;
  in
    Theory.all_axioms_of thy
    |> filter_out (fn (name, t) => Symtab.defined defs name orelse is_typedef_axiom t orelse is_arity_axiom name)
    |> map (fn (name, _) => (#theory_long_name (Name_Space.the_entry space name), name))
  end;

(*allowed: a theory by its long name, or a whole session by "Session." *)
fun allowed_thy allowed name =
  exists (fn a => a = name orelse (String.isSuffix "." a andalso String.isPrefix a name)) allowed;

(*prints the axioms by theory; fails if a theory outside the allowed ones has one*)
fun check_axioms allowed thy =
  let
    val axs = proper_axioms thy;
    val by_thy = Symtab.dest (Symtab.make_list axs);
    val _ =
      by_thy |> List.app (fn (a, names) =>
        writeln ((if allowed_thy allowed a then "allowed  " else "NOT ALLOWED  ") ^ a ^ " (" ^
          string_of_int (length names) ^ "): " ^ commas (sort_strings names)));
    val bad = filter_out (allowed_thy allowed o #1) by_thy;
  in
    if null bad then ()
    else error ("Axioms outside the allowed theories: " ^ commas (map #1 bad))
  end;

(*prints the oracles of the theorems; fails if one is not among the allowed names*)
fun check_oracles allowed thms =
  let
    val names =
      Thm_Deps.all_oracles thms |> map (#1 o #1) |> sort_distinct string_ord;
    val _ = writeln ("oracles: " ^ (if null names then "none" else commas names));
    val bad = filter_out (member (op =) allowed) names;
  in if null bad then () else error ("Oracles that are not allowed: " ^ commas bad) end;

end;
\<close>

end
