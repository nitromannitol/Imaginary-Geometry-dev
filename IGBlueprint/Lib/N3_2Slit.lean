import IGBlueprint.Lib.N76_11
import IGBlueprint.Lib.N3_1

/-! Transfer maps of the slit plane fixing one to disk self-maps fixing zero.
We use the negative of the disk coordinate in the printed proof. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical
namespace IGBlueprint.Lib.N3_2
open IGBlueprint N76

def toSlit (z : ℂ) := cay z ^ 2
def toDisk (w : ℂ) := cay (csq w)

theorem cay_ne_of_re {z : ℂ} (hz : 0 < z.re) : z ≠ -1 := by
  intro h
  norm_num [h] at hz

theorem disk_ne {z : ℂ} (hz : z ∈ D) : z ≠ -1 := by
  rintro rfl
  norm_num [D] at hz

theorem toSlit_zero : toSlit 0 = 1 := by simp [toSlit,cay_zero]

theorem toDisk_one : toDisk 1 = 0 := by simp [toDisk,csq,cay_one]

theorem toSlit_mem {z : ℂ} (hz : z ∈ D) : toSlit z ∈ Complex.slitPlane := by
  have hx := re_cay_pos (mem_ball_zero_iff.1 hz)
  rw [Complex.mem_slitPlane_iff]
  unfold toSlit
  by_cases h : (cay z).im = 0
  · left
    rw [sq,Complex.mul_re,h]
    simpa using mul_pos hx hx
  · right
    rw [sq,Complex.mul_im,mul_comm (cay z).im,← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hx.ne' h)

theorem toDisk_mem {w : ℂ} (hw : w ∈ Complex.slitPlane) : toDisk w ∈ D := by
  have h := csq_re_pos hw
  exact mem_ball_zero_iff.2 ((norm_cay_lt_one_iff (cay_ne_of_re h)).2 h)

theorem disk_slit {z : ℂ} (hz : z ∈ D) : toDisk (toSlit z) = z := by
  have he : csq (toSlit z) = cay z := eq_of_sq_eq (csq_sq _) (csq_re_nonneg _)
    (re_cay_pos (mem_ball_zero_iff.1 hz))
  rw [toDisk,he,cay_cay (disk_ne hz)]

theorem slit_disk {w : ℂ} (hw : w ∈ Complex.slitPlane) : toSlit (toDisk w) = w := by
  rw [toSlit,toDisk,cay_cay (cay_ne_of_re (csq_re_pos hw)),csq_sq]

theorem toSlit_diff {z : ℂ} (hz : z ∈ D) : DifferentiableAt ℂ toSlit z :=
  (cay_diffAt (disk_ne hz)).pow 2

theorem toDisk_diff {w : ℂ} (hw : w ∈ Complex.slitPlane) : DifferentiableAt ℂ toDisk w :=
  (cay_diffAt (cay_ne_of_re (csq_re_pos hw))).comp _ (csq_diffAt hw)

theorem chart_deriv_cancel :
    deriv toDisk 1 * deriv toSlit 0 = 1 := by
  have h₀ : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have h₁ := toDisk_diff (toSlit_mem h₀)
  have h := h₁.hasDerivAt.comp (0 : ℂ) (toSlit_diff h₀).hasDerivAt
  have he : toDisk ∘ toSlit =ᶠ[𝓝 0] id :=
    (N3_1.isOpen_D.eventually_mem h₀).mono fun _ hz => disk_slit hz
  have hh := h.unique ((hasDerivAt_id' (0 : ℂ)).congr_of_eventuallyEq he)
  rwa [toSlit_zero] at hh

def padChart (f : ℂ → ℂ) (z : ℂ) :=
  if z ∈ D then toDisk (f (toSlit z)) else 0

theorem padChart_at (f : ℂ → ℂ) {z : ℂ} (hz : z ∈ D) :
    padChart f z = toDisk (f (toSlit z)) := if_pos hz

theorem padChart_self {f : ℂ → ℂ}
    (hd : ∀ z ∈ Complex.slitPlane, DifferentiableAt ℂ f z)
    (hm : MapsTo f Complex.slitPlane Complex.slitPlane) (he : f 1 = 1)
    (hp : ∃ r : ℝ, 0 < r ∧ deriv f 1 = (r : ℂ)) :
    N3_1.SelfProp (padChart f) := by
  have h (z : ℂ) (hz : z ∈ D) : HasDerivAt (padChart f)
      (deriv toDisk (f (toSlit z)) * (deriv f (toSlit z) * deriv toSlit z)) z := by
    have h₁ := (hd _ (toSlit_mem hz)).hasDerivAt.comp z (toSlit_diff hz).hasDerivAt
    have h₂ := (toDisk_diff (hm (toSlit_mem hz))).hasDerivAt.comp z h₁
    exact h₂.congr_of_eventuallyEq ((N3_1.isOpen_D.eventually_mem hz).mono fun _ hx =>
      padChart_at _ hx)
  have h₀ : (0 : ℂ) ∈ D := mem_ball_self one_pos
  obtain ⟨r,hr,her⟩ := hp
  refine ⟨fun z hz => (h z hz).differentiableAt.differentiableWithinAt,
    fun z hz => ?_,?_,r,hr,?_,fun _ hz => if_neg hz⟩
  · rw [padChart_at f hz]
    exact toDisk_mem (hm (toSlit_mem hz))
  · rw [padChart_at f h₀,toSlit_zero,he,toDisk_one]
  · rw [(h _ h₀).deriv,toSlit_zero,he,her,mul_left_comm,chart_deriv_cancel,mul_one]

theorem padChart_comp {f g : ℂ → ℂ} (hf : f 1 = 1)
    (hg : MapsTo g Complex.slitPlane Complex.slitPlane) :
    padChart (f ∘ g) = padChart f ∘ padChart g := by
  funext z
  by_cases h : z ∈ D
  · rw [Function.comp_apply,padChart_at g h,padChart_at f (toDisk_mem (hg (toSlit_mem h))),
      slit_disk (hg (toSlit_mem h)),padChart_at _ h]
    rfl
  · have h₀ : (0 : ℂ) ∈ D := mem_ball_self one_pos
    rw [Function.comp_apply,show padChart g z = 0 from if_neg h,padChart_at f h₀,toSlit_zero,
      hf,toDisk_one]
    exact if_neg h

end IGBlueprint.Lib.N3_2
