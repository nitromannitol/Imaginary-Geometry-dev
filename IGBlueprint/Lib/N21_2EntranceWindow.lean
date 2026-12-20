import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.KoebeAreaBound

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib

/-- A deterministic exhaustion of the punctured physical plane, each
window contained in every stationary exterior at its earlier cut. -/
def entranceWindow (n : ℕ) : Window :=
  ⟨{z : ℂ | 5*Real.exp (-(n:ℝ))<‖z‖},isOpen_lt continuous_const continuous_norm⟩

theorem entranceWindow_mono : Monotone entranceWindow := by
  intro n m hnm z hz
  change 5*Real.exp (-(m:ℝ))<‖z‖
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast neg_le_neg (show (n:ℝ)≤m by exact_mod_cast hnm))) (by norm_num)).trans_lt hz

theorem entranceWindow_subset_exterior {e : PlaneRay} (he : e.generated) (n : ℕ) :
    points (entranceWindow n)⊆e.exterior (-(n:ℝ)) := by
  intro z hz
  by_contra hn
  have hb := (KoebeAreaBound.generated_exterior_estimates he (-(n:ℝ))).1 z hn
  change 5*Real.exp (-(n:ℝ))<‖z‖ at hz
  linarith [Real.exp_pos (-(n:ℝ))]

theorem entranceWindow_union : (⋃ n : ℕ,points (entranceWindow n))=({0}:Set ℂ)ᶜ := by
  ext z
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := mem_iUnion.1 hz
    exact mem_compl_singleton_iff.2 (by have : 0<‖z‖ := (by positivity : 0<5*Real.exp (-(n:ℝ))).trans hn; exact norm_pos_iff.1 this)
  · intro hz
    have hn := norm_pos_iff.mpr (mem_compl_singleton_iff.1 hz)
    have ht : Tendsto (fun n : ℕ=>5*Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero,Function.comp_apply] using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul 5
    obtain ⟨n,hn'⟩ := (ht.eventually (gt_mem_nhds hn)).exists
    exact mem_iUnion.2 ⟨n,hn'⟩

/-- A fixed physical bump supplies the same height anchoring test for
all members of the exhaustion. -/
def entranceAnchor : Test (entranceWindow 0) := by
  let b : ContDiffBump (7:ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨b.normed volume,b.contDiff_normed,b.hasCompactSupport_normed,?_⟩
  rw [b.tsupport_normed_eq]
  intro z hz
  have hn : ‖z-(7:ℂ)‖≤1 := by simpa [b,mem_closedBall,dist_eq_norm] using hz
  have hh := norm_add_le ((7:ℂ)-z) z
  rw [sub_add_cancel] at hh
  have h7 : ‖(7:ℂ)‖=7 := by exact_mod_cast Complex.norm_natCast 7
  rw [norm_sub_rev,h7] at hh
  have hh' : (5:ℝ)<‖z‖ := by linarith
  simpa [entranceWindow,points] using hh'

theorem mass_entranceAnchor : mass entranceAnchor=1 := by
  unfold entranceAnchor mass
  exact ContDiffBump.integral_normed (μ:=volume) _

def entranceAnchorAt (n : ℕ) : Test (entranceWindow n) :=
  asTest _ entranceAnchor

theorem mass_entranceAnchorAt (n : ℕ) : mass (entranceAnchorAt n)=1 := by
  rw [entranceAnchorAt,mass_asTest (entranceWindow_mono (Nat.zero_le n)),mass_entranceAnchor]

theorem anchor_restrict_entrance (n : ℕ) (r : ℝ) (g : Fld (entranceWindow (n+1))) :
    restrictField (entranceWindow n) (anchorField r (entranceAnchorAt (n+1)) g) =
      anchorField r (entranceAnchorAt n) (restrictField (entranceWindow n) g) := by
  have hs : asTest (entranceWindow (n+1)) (entranceAnchorAt n)=entranceAnchorAt (n+1) := by
    ext z
    have hval {U V : Window} (h : V≤U) (φ : Test V) :
        asTest U φ z=φ z := by
      rw [N2_3R.asTest_eq h]
      simp [N2_3R.incl,TestFunction.monoCLM_apply,h]
    rw [hval (entranceWindow_mono (Nat.le_succ n)),entranceAnchorAt,entranceAnchorAt,
      hval (entranceWindow_mono (Nat.zero_le n)),hval (entranceWindow_mono (Nat.zero_le (n+1)))]
  rw [← hs,anchorField_restrict (entranceWindow_mono (Nat.le_succ n))]

end IGBlueprint.Lib.N21_2
