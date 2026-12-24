import IGBlueprint.Lib.N79_1DlnReg
import IGBlueprint.Lib.N79_1SndRayBase
import IGBlueprint.Lib.N79_1HitHitRoot
import IGBlueprint.Lib.N2_3Write

/-!
# 79.1, `RestartCut`: the map between two cuts of one line

`J₁` and `J` are cuts of `I`, `J` the later one, and `Ψ` reads the closed strip of `J` in the closed strip of `J₁` (`Between`).
`between_closes`: `Ψ` is the closed extension of every map which reads the open strip of `J` in `J₁`. No probability.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N79_1Dlu

open IGBlueprint AnnularCut IGBlueprint.Lib IGBlueprint.QGrow IGBlueprint.Root79Transport IGBlueprint.Root79Line2 IGBlueprint.Root79Tail
open Set Filter Topology
open scoped Real Classical

/-- `Φ` lifts the strip of `J` to the strip of `I`, with the outer edges matched at height 0. -/
def LiftOn (I J : AnnularCut) (Φ : ℂ → ℂ) : Prop :=
  ContinuousOn Φ J.openStrip ∧ (∀ w ∈ J.openStrip, Φ w ∈ I.openStrip ∧ I.logPoint (Φ w) = J.logPoint w) ∧
    Tendsto Φ (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 (I.modulus : ℂ))

/-- Two such maps agree. The proof is the one of `Root79Line2.reads_unique`, which asks for the arms too. -/
theorem lift_unique {I J : AnnularCut} {Φ Ψ : ℂ → ℂ} (hI : I.marked) (hJ : J.marked)
    (h1 : LiftOn I J Φ) (h2 : LiftOn I J Ψ) : EqOn Φ Ψ J.openStrip := by
  have hm : 0 < J.modulus := hJ.2.2.2.1
  have hS : J.openStrip = Complex.re ⁻¹' Ioo 0 J.modulus := rfl
  have hconn : IsPreconnected J.openStrip := by
    rw [hS]
    exact ((convex_Ioo (0 : ℝ) J.modulus).linear_preimage Complex.reLm).isPreconnected
  have hturn : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  set f : ℂ → ℂ := fun w => (Φ w - Ψ w) / (2 * π * Complex.I) with hf
  have hfc : ContinuousOn f J.openStrip := (h1.1.sub h2.1).div_const _
  have hint : MapsTo f J.openStrip (range ((↑) : ℤ → ℂ)) := by
    intro w hw
    obtain ⟨ha, ea⟩ := h1.2.1 w hw
    obtain ⟨hb, eb⟩ := h2.2.1 w hw
    obtain ⟨k, hk⟩ := logPoint_fibre hI ha hb (ea.trans eb.symm)
    refine ⟨k, ?_⟩
    change (k : ℂ) = (Φ w - Ψ w) / (2 * π * Complex.I)
    rw [hk, add_sub_cancel_left, mul_div_cancel_right₀ _ hturn]
  -- the integer is the same at all points
  have hconst : ∀ x ∈ J.openStrip, ∀ y ∈ J.openStrip, f x = f y := by
    intro x hx y hy
    have hre : ContinuousOn (fun w => (f w).re) J.openStrip := Complex.continuous_re.comp_continuousOn hfc
    have hval : ∀ w ∈ J.openStrip, ∃ k : ℤ, (k : ℂ) = f w := fun w hw => hint hw
    obtain ⟨k, hk⟩ := hval x hx
    obtain ⟨l, hl⟩ := hval y hy
    have key : k = l := by
      by_contra hne
      have hbetween : ∃ t : ℝ, t ∈ uIcc (k : ℝ) l ∧ ∀ n : ℤ, (n : ℝ) ≠ t := by
        refine ⟨((min k l : ℤ) : ℝ) + 1/2, ?_, ?_⟩
        · have hlt : min k l + 1 ≤ max k l := by
            rcases lt_or_gt_of_ne hne with h | h
            · rw [min_eq_left h.le, max_eq_right h.le]; omega
            · rw [min_eq_right h.le, max_eq_left h.le]; omega
          have hlt' : ((min k l : ℤ) : ℝ) + 1 ≤ ((max k l : ℤ) : ℝ) := by exact_mod_cast hlt
          rw [uIcc, mem_Icc]
          push_cast at hlt' ⊢
          constructor <;> linarith
        · intro n hn
          have : (2 * n : ℤ) = 2 * min k l + 1 := by
            have : (2 * (n : ℝ)) = 2 * ((min k l : ℤ) : ℝ) + 1 := by rw [hn]; ring
            exact_mod_cast this
          omega
      obtain ⟨t, ht, hno⟩ := hbetween
      have hxk : (f x).re = k := by rw [← hk]; simp
      have hyl : (f y).re = l := by rw [← hl]; simp
      have himg := (hconn.image _ hre).ordConnected.uIcc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      rw [hxk, hyl] at himg
      obtain ⟨w, hw, hwt⟩ := himg ht
      obtain ⟨n, hn⟩ := hval w hw
      exact hno n (by rw [← hwt]; change (n : ℝ) = (f w).re; rw [← hn]; simp)
    rw [← hk, ← hl, key]
  -- and the limit at the modulus makes it zero
  have hne : (𝓝[J.openStrip] (J.modulus : ℂ)).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [hS, Complex.closure_preimage_re, closure_Ioo hm.ne]
    simpa using hm.le
  have hlim : Tendsto f (𝓝[J.openStrip] (J.modulus : ℂ)) (𝓝 0) := by
    have h := (h1.2.2.sub h2.2.2).div_const (2 * π * Complex.I)
    simpa [hf] using h
  intro w hw
  have hev : ∀ᶠ z in 𝓝[J.openStrip] (J.modulus : ℂ), f z = f w :=
    eventually_nhdsWithin_of_forall fun z hz => hconst z hz w hw
  have h0 : f w = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm)) hlim
  have := (div_eq_zero_iff.1 h0).resolve_right hturn
  exact sub_eq_zero.1 this

/-- More stub, smaller region. -/
theorem region_anti {J₁ J : AnnularCut} (ho : J.outer = J₁.outer) (h : J₁.stub.trace ⊆ J.stub.trace) :
    J.region ⊆ J₁.region := fun _ hx => ⟨ho ▸ hx.1, fun k => hx.2 (N79_1Dln.fill_mono h k)⟩

theorem window_anti {J₁ J : AnnularCut} (ho : J.outer = J₁.outer) (h : J₁.stub.trace ⊆ J.stub.trace) :
    J.window ≤ J₁.window := interior_mono fun _ hz => region_anti ho h hz

variable {I J₁ J : AnnularCut} {Φ₀ Φ₁ Φ₂ Φc Ψ : ℂ → ℂ}

theorem between_comm (c₁ : Closes I J₁ Φ₀ Φ₁) (c : Closes I J Φ₂ Φc) (bt : Between J₁ Φ₁ J Φc Ψ) {w : ℂ}
    (hw : w ∈ closedStrip J.modulus) : J₁.logPoint (Ψ w) = J.logPoint w := by
  rw [← c₁.comm _ (bt.2.1 hw), ← c.comm w hw]
  exact congrArg I.logPoint (bt.2.2.1 hw)

theorem between_edge (c₁ : Closes I J₁ Φ₀ Φ₁) (c : Closes I J Φ₂ Φc) (bt : Between J₁ Φ₁ J Φc Ψ) {w : ℂ}
    (hw : w ∈ closedStrip J.modulus) : w.re = J.modulus ↔ (Ψ w).re = J₁.modulus := by
  rw [c.edge w hw, c₁.edge _ (bt.2.1 hw)]
  have e : Φ₁ (Ψ w) = Φc w := bt.2.2.1 hw
  rw [e]

/-- `Ψ` takes the open strip to the open strip: a point read on the inner edge of `J₁` is on the stub of `J₁`. -/
theorem between_lift (h₁ : J₁.marked) (ho : J.outer = J₁.outer) (sub : J₁.stub.trace ⊆ J.stub.trace) (hJ : J.marked)
    (c₁ : Closes I J₁ Φ₀ Φ₁) (c : Closes I J Φ₂ Φc) (bt : Between J₁ Φ₁ J Φc Ψ) : LiftOn J₁ J Ψ := by
  have cl : J.openStrip ⊆ closedStrip J.modulus := fun _ hw => ⟨le_of_lt hw.1, le_of_lt hw.2⟩
  refine ⟨bt.1.mono cl, fun w hw => ⟨?_, between_comm c₁ c bt (cl hw)⟩, bt.2.2.2⟩
  have m := bt.2.1 (cl hw)
  refine ⟨lt_of_le_of_ne m.1 fun h => ?_, lt_of_le_of_ne m.2 fun h => (ne_of_lt hw.2) ((between_edge c₁ c bt (cl hw)).2 h)⟩
  have hr : J₁.logPoint (Ψ w) ∈ J₁.region := by
    rw [between_comm c₁ c bt (cl hw)]
    exact region_anti ho sub (logPoint_mem_region hJ hw)
  exact hr.2 fun h2 => connectedComponentIn_subset _ _ h2 ((strip_facts J₁ h₁).edge _ h.symm)

/-- **`Ψ` closes every reading of `J` in `J₁`.** -/
theorem between_closes (h₁ : J₁.marked) (hJ : J.marked) (ho : J.outer = J₁.outer) (sub : J₁.stub.trace ⊆ J.stub.trace)
    (c₁ : Closes I J₁ Φ₀ Φ₁) (c : Closes I J Φ₂ Φc) (bt : Between J₁ Φ₁ J Φc Ψ) {A : Curve} {Φ : ℂ → ℂ} (r : Reads J₁ A J Φ) :
    Closes J₁ J Φ Ψ := by
  refine ⟨bt.1, (lift_unique h₁ hJ (between_lift h₁ ho sub hJ c₁ c bt) ⟨r.1, r.2.1, r.2.2.1⟩), fun w hw => bt.2.1 hw,
    fun w hw => between_comm c₁ c bt hw, fun w hw => between_edge c₁ c bt hw, ?_⟩
  obtain ⟨M, hM⟩ := c.near
  obtain ⟨M₁, hM₁⟩ := c₁.near
  refine ⟨M + M₁, fun w hw => ?_⟩
  have e : Φ₁ (Ψ w) = Φc w := bt.2.2.1 hw
  have a := abs_le.1 (hM w hw)
  have b := abs_le.1 (hM₁ _ (bt.2.1 hw))
  rw [e] at b
  exact abs_le.2 ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩

end IGBlueprint.Lib.N79_1Dlu
