import IGBlueprint.Lib.N4_6ClockAlive
import IGBlueprint.Lib.N15_1Grow

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open StrongMarkov N4_6ClockAlive N4_6PrefixGeom

/-- A generated infinite stage with simple full directed path has
injective capacity trace and the actual new-record geometry. The
strict growth of filled hulls excludes a constant capacity interval. -/
theorem simple_stage_of_simple_path {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0=0) (htop : a.life=⊤)
    (hs : a.path.Simple) : N2_8.SimpleStage a := by
  have hL := clock_raw_pos_alive hg hW h0 (by rw [htop]; exact ENNReal.zero_lt_top)
  have hi : Function.Injective a.η := by
    suffices h : ∀ u v : ℝ≥0,u<v → a.η u≠a.η v by
      intro u v he
      rcases lt_trichotomy u v with huv|huv|huv
      · exact (h u v huv he).elim
      · exact huv
      · exact (h v u huv he.symm).elim
    intro u v huv he
    have hcl : cl a u=cl a v := hs (cl_mem a u) (cl_mem a v)
      ((run_cl_eq hg hL u).trans ((congrArg pt he).trans (run_cl_eq hg hL v).symm))
    have hconst (z : ℝ≥0) (hz : z∈Icc u v) : a.η z=a.η u := by
      have hcl' : cl a z=cl a u := le_antisymm ((cl_mono a hz.2).trans_eq hcl.symm) (cl_mono a hz.1)
      exact OnePoint.coe_injective ((run_cl_eq hg hL z).symm.trans
        ((congrArg a.path.run hcl').trans (run_cl_eq hg hL u)))
    have hv : (v:ℝ≥0∞)<a.life := by rw [htop]; exact ENNReal.coe_lt_top
    apply N15_1.eta_grows hg.1 hW h0 huv hv
    rintro _ ⟨z,hz,rfl⟩
    exact Or.inl ⟨u,⟨by positivity,le_rfl⟩,(hconst z hz).symm⟩
  exact N2_8.simpleStage_of hg.1 hW h0 hi.injOn

end IGBlueprint.Lib.N62_4
