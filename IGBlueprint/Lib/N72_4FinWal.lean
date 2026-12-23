import IGBlueprint.Lib.N72_4FinBnk
import IGBlueprint.Lib.N72_3FinCfg

/-!
# Node 72.4, `SeenStep`: the walls near a real point

`wall_near`: near a time in `(0, 1)` a wall from the root is the image of a piece of a line of the plane, with an increasing clock.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real
open Real (sigmoid)

namespace IGBlueprint.Lib.N72_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin.Cfg
open IGBlueprint.Lib.N48_4Fin (sig_mem lt_sig)

/-- A piece of a proper line has an increasing clock. -/
theorem piece_clock {f : ℝ → ℂ} (hf : N29_1.ProperLine f) (c : ℝ) :
    ∃ ω : ℝ → ℝ, ContinuousOn ω (Ioo 0 1) ∧ StrictMonoOn ω (Ioo 0 1) ∧ ∀ u ∈ Ioo (0:ℝ) 1, ω u < c ∧ (wp f (sigmoid c)).run u = pt (sc (f (ω u))) := by
  have hσ := sig_mem c
  obtain ⟨ψ, h⟩ := exists_wc hf hσ
  set σ := sigmoid c
  have hiv : ∀ u ∈ Icc (0:ℝ) 1, Function.invFunOn ψ (Icc 0 σ) u ∈ Icc 0 σ ∧ ψ (Function.invFunOn ψ (Icc 0 σ) u) = u := fun u hu =>
    ⟨Function.invFunOn_mem (h.surj u hu), Function.invFunOn_eq (h.surj u hu)⟩
  set ι := Function.invFunOn ψ (Icc 0 σ)
  have hm : StrictMonoOn ι (Icc 0 1) := fun u hu v hv huv => by
    by_contra hn
    have := h.mono.monotoneOn (hiv v hv).1 (hiv u hu).1 (not_lt.1 hn)
    rw [(hiv u hu).2, (hiv v hv).2] at this
    exact absurd huv (not_lt.2 this)
  have hin : ∀ u ∈ Ioo (0:ℝ) 1, ι u ∈ Ioo 0 σ := fun u hu => by
    have h1 := hiv u (Ioo_subset_Icc_self hu)
    refine ⟨lt_of_le_of_ne h1.1.1 fun e => ?_, lt_of_le_of_ne h1.1.2 fun e => ?_⟩
    · have := h1.2; rw [← e, h.zero] at this; exact hu.1.ne this
    · have := h1.2; rw [e, h.one] at this; exact hu.2.ne this.symm
  have hκ : N62_7Fin.Clk fun u => ι u / σ := by
    refine ⟨fun u hu v hv huv => div_le_div_of_nonneg_right (hm.monotoneOn hu hv huv) hσ.1.le, fun u hu => ?_, fun t ht => ?_⟩
    · exact ⟨div_nonneg (hiv u hu).1.1 hσ.1.le, (div_le_one hσ.1).2 (hiv u hu).1.2⟩
    · have h1 : σ * t ∈ Icc 0 σ := piece_mem hσ ht
      refine ⟨ψ (σ * t), h.mem _ h1, ?_⟩
      have h2 := hiv _ (h.mem _ h1)
      show ι (ψ (σ * t)) / σ = t
      rw [h.mono.injOn h2.1 h1 h2.2]; exact mul_div_cancel_left₀ _ hσ.1.ne'
  have hc : ContinuousOn ι (Icc 0 1) := by
    refine (hκ.cont.mul (continuousOn_const (c := σ))).congr fun u _ => ?_
    exact (div_mul_cancel₀ _ hσ.1.ne').symm
  have hI : ∀ u ∈ Ioo (0:ℝ) 1, ι u ∈ Ioo (0:ℝ) 1 := fun u hu => ⟨(hin u hu).1, (hin u hu).2.trans hσ.2⟩
  have hmono : StrictMonoOn (fun u => N29_5Fin.lt (ι u)) (Ioo 0 1) := fun u hu v hv huv =>
    (N29_5Fin.lt_strictMono.lt_iff_lt (hI u hu) (hI v hv)).2 (hm (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv)
  refine ⟨fun u => N29_5Fin.lt (ι u), ?_, hmono, fun u hu => ⟨?_, ?_⟩⟩
  · exact N29_5Fin.continuousOn_lt.comp (hc.mono Ioo_subset_Icc_self) hI
  · show N29_5Fin.lt (ι u) < c
    rw [← lt_sig c, N29_5Fin.lt_strictMono.lt_iff_lt (hI u hu) (sig_mem c)]; exact (hin u hu).2
  · have h1 := h.run _ (hiv u (Ioo_subset_Icc_self hu)).1
    rw [(hiv u (Ioo_subset_Icc_self hu)).2, wf_mid f (hI u hu)] at h1
    exact h1

section Wall
variable {e : Prop} {a b : Passage} {T : Set Lens} {d : InwardLift} {s : ℝ} {E : ℂ → ℂ} {Y : ℝ → ℂ} {x₀ y₀ y₁ t₁ q : ℝ}

/-- The point of the plane of a point in turns. -/
def tn (z : ℂ) : ℂ := z * (fullTurn * Complex.I)

theorem tn_real (x : ℝ) : tn x = ax x := (ax_mul x).symm
theorem tn_re (z : ℂ) : (tn z).re = -(fullTurn * z.im) := N72_3Fin.Cfg.bk_re z

variable (h : Cy e a b T d s E Y x₀ y₀ y₁ t₁ q)
include h

/-- **A wall near a real point.** The left wall is a piece of `b`, the right wall a piece of `a`. -/
theorem wall_near (σ : Side) : ∃ ω : ℝ → ℝ, ContinuousOn ω (Ioo 0 1) ∧ StrictMonoOn ω (Ioo 0 1) ∧
    ∀ u ∈ Ioo (0:ℝ) 1, ω u < σ.select x₀ y₁ ∧ ∃ z : ℂ, 0 ≤ z.im ∧ (Zb a b E x₀ y₁ q σ).run u = pt z ∧ E (tn z) = (σ.select b a).pos (ω u) := by
  have key : ∀ {w : ℂ}, w ∈ Nw a b y₁ x₀ → 0 ≤ (sc (Fw b E w)).im ∧ E (tn (sc (Fw b E w))) = w := fun {w} hw => by
    obtain ⟨h1, h2⟩ := h.fw_spec hw
    refine ⟨?_, ?_⟩
    · rw [sc_im]; exact div_nonneg (neg_nonneg.2 h1) ft_pos.le
    · unfold tn sc; rw [div_mul_cancel₀ _ ci_ne]; exact h2
  cases σ
  · obtain ⟨ω, h1, h2, h3⟩ := piece_clock h.line_g x₀
    refine ⟨ω, h1, h2, fun u hu => ⟨(h3 u hu).1, _, (key (h.nwb (h3 u hu).1)).1, ?_, (key (h.nwb (h3 u hu).1)).2⟩⟩
    rw [← gl_lt (h3 u hu).1]; exact (h3 u hu).2
  · obtain ⟨ω, h1, h2, h3⟩ := piece_clock h.line_f y₁
    refine ⟨ω, h1, h2, fun u hu => ⟨(h3 u hu).1, _, (key (h.nwa (h3 u hu).1)).1, ?_, (key (h.nwa (h3 u hu).1)).2⟩⟩
    rw [← fl_lt (a := a) (b := b) (q := q) (h3 u hu).1]; exact (h3 u hu).2

end Wall

end IGBlueprint.Lib.N72_4Fin
