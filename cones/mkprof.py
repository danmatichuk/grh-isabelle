import sys

# a profile theory: the side check of a cone's target, profiled from the main thread
mod, kind, secs, sx = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
thy = r'''theory Prof
  imports CIC_Port.CIC_Module
begin
text \<open>Where the time goes in the side check of the first declaration of a cone's target: a
  profile of the seconds after the load, written to a file.\<close>
declare [[lean_trust = true]]
lean_module "/cygdrive/d/Code/grh-lean/cones/SX/MOD.base.sexp"
declare [[lean_trust = false, lean_skip_proofs = true, lean_side_proofs = true, lean_keep_all = true,
  lean_search = false, lean_certify_futures = 8, lean_plan_dir = "/cygdrive/d/Code/grh-lean/cones/prof/Prof",
  lean_module_log = "/cygdrive/d/Code/grh-lean/cones/prof/Prof/prof.log"]]
lean_module "/cygdrive/d/Code/grh-lean/cones/SX/MOD.target.sexp"
ML \<open>
  let
    fun out l =
      File.write (Path.explode "/cygdrive/d/Code/grh-lean/cones/prof/OUT.txt")
        (cat_lines (map (fn (n, s) => string_of_int n ^ "\t" ^ s)
          (sort (fn ((a, _), (b, _)) => int_ord (b, a)) l)));
  in
    PolyML.Profiling.profileStream out PolyML.Profiling.PROFK
      (fn () => Time.sleep (Time.fromSeconds SECS)) ()
  end
\<close>
end
'''
thy = (thy.replace('SX', sx).replace('MOD', mod).replace('OUT', kind + '_' + mod.split('.')[-1])
          .replace('PROFK', {'time': 'ProfileTime', 'alloc': 'ProfileAllocations'}[kind])
          .replace('SECS', secs))
open('D:/Code/grh-lean/cones/prof/Prof/Prof.thy', 'w', newline='\n').write(thy)
print('ok')
