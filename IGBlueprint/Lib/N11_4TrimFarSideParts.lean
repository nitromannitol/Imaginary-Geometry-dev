import IGBlueprint.Lib.N11_4TrimCommonChart
import IGBlueprint.Lib.N11_4TrimLanding
import IGBlueprint.Lib.N11_4TrimSideChoice
import IGBlueprint.Lib.N11_4TrimSideOff
import IGBlueprint.Lib.N11_4TrimNearCross
import IGBlueprint.Lib.N11_4TrimFarMark
import IGBlueprint.Lib.N11_4TrimFarFlank
import IGBlueprint.Lib.N11_4TrimFarStmt
import IGBlueprint.Lib.N11_4TrimSideNear

/-!
# Node 11.4: the parts of the far side of the alternative chord

`FarSideAt` with `re = farRe` (the first hit of the closed cap after `rg`) and `U = farU` (beyond which the chord's own side is in the cap),
cut into stand-alone lemmas over the record `FarGate` of what the near side and the gate give.  The assembly of `TrimFarSideStep` is at the end.
Two facts are open and are premises of the assembly: `FarBeyondStep` and `FarSeenStep`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Complex Metric
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The closed cap at the far end, which is cut out of `capPart`. -/
def farCap (J₁ : Junction) (x : MidChord) : Set Sph := closure (J₁.e.near (x.D₁ - 9 / 2 * J₁.L))

/-- **`re`**: the first time after `rg` at which the side of the alternative chord is in the closed cap. -/
def farRe (J₀ J₁ : Junction) (κ : Shape) (Φ : MidRec → SphereMap) (x : MidChord) (s : Side) (rg : ℝ) : ℝ :=
  sInf {r | rg ≤ r ∧ midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farCap J₁ x}

/-- **`U`**: one more than the last time at which the side of the chord itself is off the closed cap. -/
def farU (J₁ : Junction) (x : MidChord) (s : Side) : ℝ :=
  sSup {w | 0 ≤ w ∧ x.d.f (realPt (s.sign * w)) ∉ farCap J₁ x} + 1

/-- What the near side and the gate give beyond `rg`. -/
structure FarGate (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (Φ : MidRec → SphereMap) (x : MidChord)
    (s : Side) (rg : ℝ) : Prop where
  pos : 0 < rg
  moved : ∀ r, rg < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ movedCross J₀ κ (trim J₀ J₁ κ x)
  on : ∀ᶠ r in 𝓝[>] rg, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x)
  near : ∀ᶠ r in 𝓝[>] rg, ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)), midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x
  offGate : ∀ r, rg < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farCap J₁ x →
    midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x) →
    ∀ i, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ phys (x.key J₀ J₁ κ) i '' transverse

variable {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
  {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
  {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {c : SphereMap} {V : Region} {rc rg : ℝ} {F : Finset ℝ}

private theorem isOpen_near' (e : End) (d : ℝ) : IsOpen (e.near d) := by
  have := (isOpen_nearFam e 0).preimage (Continuous.prodMk (continuous_const (y := d)) (continuous_id (X := Sph)))
  simpa using this

/-- Windows at the two ends are apart when their depths add to something nonnegative. -/
private theorem near_apart {e₀ e₁ : End} (he : e₀ ≠ e₁) {d₀ d₁ : ℝ} (hd : 0 ≤ d₀ + d₁) : Disjoint (e₀.near d₀) (e₁.near d₁) := by
  have key : ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ + c₁ → ∀ z : Sph, low (-c₀) z → ¬ low (-c₁) (exchange z) := by
    intro c₀ c₁ hc z h0 h1
    induction z using OnePoint.rec with
    | infty =>
      rcases h0 with h0 | ⟨h0, -⟩
      · exact OnePoint.infty_ne_coe _ h0
      · exact h0 rfl
    | coe w =>
      by_cases hw : w = 0
      · subst hw
        rw [show (OnePoint.some (0:ℂ) : Sph) = pt 0 from rfl, show exchange (pt 0) = pole from N17_2Ends.exchange_pt_zero] at h1
        rcases h1 with h1 | ⟨h1, -⟩
        · exact OnePoint.infty_ne_coe _ h1
        · exact h1 rfl
      · change low (-c₀) (pt w) at h0
        change low (-c₁) (exchange (pt w)) at h1
        rw [N6_3.exchange_pt hw] at h1
        have nz : ∀ v : ℂ, v ≠ 0 → (pt v : Sph) ≠ pt 0 := fun v hv e => hv (OnePoint.coe_injective e)
        rcases h0 with h0 | ⟨-, h0⟩
        · exact nz w hw h0
        rcases h1 with h1 | ⟨-, h1⟩
        · exact nz _ (neg_ne_zero.2 (inv_ne_zero hw)) h1
        have l0 : level (pt w) = Real.log ‖w‖ := rfl
        have l1 : level (pt (-w⁻¹)) = -Real.log ‖w‖ := by
          show Real.log ‖-w⁻¹‖ = _
          rw [norm_neg, norm_inv, Real.log_inv]
        rw [l0] at h0
        rw [l1] at h1
        linarith
  rw [Set.disjoint_left]
  intro z h0 h1
  cases e₀ <;> cases e₁
  · exact he rfl
  · exact key d₀ d₁ hd z h0 h1
  · exact key d₁ d₀ (by linarith) z h1 h0
  · exact he rfl

/-- A point of a transverse arc on the boundary of the rectangle is an end of the gate on the line. -/
private theorem gate_end {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {x : MidChord} {s : Side} {i : Fin 2} {g : Gate}
    {y e₁ e₂ : ℝ} (sg : SideGate J₀ J₁ κ phys Φ x s i g y e₁ e₂) {w : ℂ} (hw : w ∈ transverse) (hr : w ∉ rect) :
    g w = realPt (s.sign * e₁) ∨ g w = realPt (s.sign * e₂) := by
  have h01 : w.im = 0 ∨ w.im = 1 := by
    have h1 := hw.1.2
    rcases h1.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases h1.2.eq_or_lt with h' | h'
    · exact Or.inr h'
    exact absurd ⟨hw.1.1, h, h'⟩ hr
  have ew : w = ⟨0, w.im⟩ := Complex.ext hw.2 rfl
  have f := sg.first
  have l := sg.last
  rcases sg.end01 with rfl | rfl <;> rcases h01 with h | h <;> rw [ew, h]
  · exact Or.inl f
  · rw [sub_zero] at l; exact Or.inr l
  · rw [sub_self] at l; exact Or.inr l
  · exact Or.inl f

/-! ### The record -/

theorem farGate_of_near (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hκ₁ : J₁.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (arc : CompletionArc J₀ J₁ κ R x) (foot : GateFoot J₀ J₁ κ phys x) 
    (far : ∀ᶠ w in 𝓝[half] pole, (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).f w ∈
      connectedComponentIn ((farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ (trim J₀ J₁ κ x)).region \
        ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) (basePt J₀ J₁ κ phys x))
    (first : FirstChartAt J₀ J₁ κ phys Φ x s c V) (near : NearSideAt J₀ J₁ κ phys Φ x s rc rg F) :
    FarGate J₀ J₁ κ phys Φ x s rg := by
  obtain ⟨rc0, hle, hstart, -, -, -, -, hon, hin⟩ := near
  set z := trim J₀ J₁ κ x with hz
  have nc : ∀ t : Side, ∃ c : ℝ, 0 < c ∧
      midF J₁ κ Φ z (realPt (t.sign * c)) = dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) z.2.2.start ∧
      (∀ r, 0 ≤ r → midF J₁ κ Φ z (realPt (t.sign * r)) = dilation (Real.exp (J₀.e.sign * (z.1.1 + (J₀.box κ).off))) z.2.2.start → r = c) ∧
      (∀ r, 0 ≤ r → r < c → midF J₁ κ Φ z (realPt (t.sign * r)) ∈ movedCross J₀ κ z ∧
        midF J₁ κ Φ z (realPt (t.sign * r)) ∈ nearWin J₀ κ z ∧ midF J₁ κ Φ z (realPt (t.sign * r)) ∉ farWin J₁ z ∧
        midF J₁ κ Φ z (realPt (t.sign * r)) ∉ ⋃ u, (z.2.1 u).trace) ∧
      (∀ r, c < r → midF J₁ κ Φ z (realPt (t.sign * r)) ∉ movedCross J₀ κ z) :=
    fun t => near_cross_once E hκ₀ hroom h ok hs arc t
  choose c c0 cq once before after using nc
  have ec : rc = c s := once s rc rc0.le hstart
  have moved : ∀ r, rg < r → midF J₁ κ Φ z (realPt (s.sign * r)) ∉ movedCross J₀ κ z :=
    fun r hr => after s r (by rw [← ec]; exact hle.trans_lt hr)
  choose i g y e₁ e₂ G h1 h2 using exists_side_gate E hκ₀ hroom h ok hs foot far c
    (fun t r a b => (before t r a b).2.2.2) after
  have hne : (capPart J₀ J₁ κ phys x).Nonempty := by
    obtain ⟨r, hr⟩ := hon.exists
    exact closure_nonempty_iff.1 ⟨_, hr⟩
  obtain ⟨hE, -, -, hsub, hreg, -⟩ := cap_facts E hκ₀ hroom h ok hs hne
  rw [← hz] at hE hreg
  have hV : capPart J₀ J₁ κ phys x ⊆ midF J₁ κ Φ z '' half := by
    have e : midF J₁ κ Φ z '' half = (farAlt J₀ J₁ κ ρ r₀ r₁ 0 Φ z).region := hE.1.2.2.1.image_eq
    rw [e]
    exact hsub.trans hreg
  -- the windows of the two ends are apart
  have apart : Disjoint (nearWin J₀ κ z) (farCap J₁ x) := by
    have hL : J₁.L = J₀.L := E.scale.symm
    have h3 := box_off_le E.ok₁ κ
    have h4 := ok.apart
    have e1 : x.height₁ J₁ κ = x.D₁ + (J₁.box κ).off := rfl
    have e0 : x.height₀ J₀ κ = z.1.1 + (J₀.box κ).off := rfl
    have := E.ok₀.pos
    refine (near_apart E.other ?_).closure_right (isOpen_near' _ _)
    linarith
  have nocap : ∀ r, c s ≤ r → r ≤ e₂ s → midF J₁ κ Φ z (realPt (s.sign * r)) ∉ farCap J₁ x := by
    intro r a b
    have := side_near_of_chain E hκ₀ hκ₁ hroom h ok hs hg arc (G s) (c0 s) (h1 s) (h2 s) (cq s)
      (fun r a b => (before s r a b).1) (after s) r ⟨a, b⟩
    exact Set.disjoint_left.1 apart this
  have foot_le : e₂ s ≤ rg := by
    by_contra hlt
    rw [not_le] at hlt
    have one : ∀ r, c s < r → r < e₂ s → midF J₁ κ Φ z (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x) →
        ∀ v ∈ closure half, midF J₁ κ Φ z v = midF J₁ κ Φ z (realPt (s.sign * r)) → v = realPt (s.sign * r) :=
      fun r a b hc => single_preimage_of_cap E hκ₀ hroom h ok hs _ (after s r a) hc (nocap r a.le b.le)
    have off := side_off_cap_of_cover E hκ₀ hκ₁ hroom h ok hs (G s) (h1 s) hV one
    have ev : ∀ᶠ r in 𝓝[>] rg, False := by
      filter_upwards [hon, Ioo_mem_nhdsGT hlt] with r a b
      exact off r (by rw [← ec]; exact hle.trans_lt b.1) b.2 a
    obtain ⟨_, k⟩ := ev.exists
    exact k
  have two : i s ≠ i s.opp := by
    intro e
    have eq_in : EqOn (g s) (g s.opp) rect := by
      intro w hw
      refine hE.1.2.2.1.injOn ((G s).maps hw) ((G s.opp).maps hw) ?_
      have hw' : w ∈ withRails := ⟨hw.1, Ioo_subset_Icc_self hw.2⟩
      rw [(G s).pic w hw', (G s.opp).pic w hw', e]
    set w₀ : ℂ := ⟨0, y s.opp⟩ with hw₀
    have y01 : y s.opp ∈ Icc (0:ℝ) 1 := by
      rcases (G s.opp).end01 with k | k <;> rw [k] <;> norm_num
    have hw₀r : w₀ ∈ withRails := ⟨by simp [hw₀], y01⟩
    have hw₀t : w₀ ∈ transverse := ⟨hw₀r, rfl⟩
    have hw₀n : w₀ ∉ rect := by
      intro k
      have k2 : y s.opp ∈ Ioo (0:ℝ) 1 := k.2
      rcases (G s.opp).end01 with k' | k' <;> rw [k'] at k2
      exacts [lt_irrefl _ k2.1, lt_irrefl _ k2.2]
    set seg : ℝ → ℂ := fun u => ⟨0, u⟩ with hseg
    have segc : Continuous seg := Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    have inner : seg '' Ioo 0 1 ⊆ rect := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨by simp [hseg], hu⟩
    have rails : seg '' Icc 0 1 ⊆ withRails := by
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨by simp [hseg], hu⟩
    have cl : seg '' Icc 0 1 ⊆ closure (seg '' Ioo 0 1) := by
      have := image_closure_subset_closure_image (s := Ioo (0:ℝ) 1) segc
      rwa [closure_Ioo (zero_ne_one' ℝ)] at this
    have eq_all : EqOn (g s) (g s.opp) (seg '' Icc 0 1) :=
      (eq_in.mono inner).of_subset_closure ((G s).cont.mono rails) ((G s.opp).cont.mono rails)
        (image_mono Ioo_subset_Icc_self) cl
    have k := eq_all (mem_image_of_mem seg y01)
    change g s w₀ = g s.opp w₀ at k
    rw [show g s.opp w₀ = realPt (s.opp.sign * e₁ s.opp) from (G s.opp).first] at k
    have pos₁ := (G s.opp).pos
    have pos₂ := (G s).pos
    have pos₃ := (G s).pos.trans (G s).lt
    rcases gate_end (G s) hw₀t hw₀n with k' | k' <;> rw [k'] at k <;>
      have k2 := Complex.ofReal_injective (OnePoint.coe_injective k) <;>
      cases s <;> simp only [Side.sign, Side.opp] at k2 pos₁ pos₂ pos₃ <;> linarith
  refine ⟨rc0.trans_le hle, moved, hon, hin, ?_⟩
  rintro r hr hnc hc i₀ ⟨w, hw, e⟩
  have single := single_preimage_of_cap E hκ₀ hroom h ok hs (s.sign * r) (moved r hr) hc hnc
  obtain ⟨t, ht⟩ : ∃ t, i t = i₀ := by
    by_cases k : i s = i₀
    · exact ⟨s, k⟩
    · refine ⟨s.opp, ?_⟩
      have := two
      omega
  subst ht
  have gw : g t w ∈ closure half := by
    by_cases k : w ∈ rect
    · exact subset_closure ((G t).maps k)
    · obtain ⟨u, hu⟩ := (G t).rails w ⟨hw.1, k⟩
      rw [hu]
      exact N2_9.pt_mem_closure_half (by simp)
  have ev : g t w = realPt (s.sign * r) := single _ gw (((G t).pic w hw.1).trans e)
  have nr : w ∉ rect := by
    intro k
    have k2 := (G t).maps k
    rw [ev] at k2
    obtain ⟨v, hv, ev'⟩ := k2
    have v0 : (0:ℝ) < v.im := hv
    rw [show v = ((s.sign * r : ℝ) : ℂ) from OnePoint.coe_injective ev'] at v0
    exact lt_irrefl (0:ℝ) v0
  have rpos : 0 < r := (rc0.trans_le hle).trans hr
  have final : ∀ e' : ℝ, 0 < e' → g t w = realPt (t.sign * e') → t = s ∧ r = e' := by
    intro e' e0 k
    rw [ev] at k
    have k2 := Complex.ofReal_injective (OnePoint.coe_injective k)
    cases s <;> cases t <;> simp only [Side.sign] at k2
    all_goals first
      | exact ⟨rfl, by linarith⟩
      | exact absurd k2 (by intro; linarith)
  rcases gate_end (G t) hw nr with k | k
  · obtain ⟨rfl, k'⟩ := final _ (G t).pos k
    have := (G t).lt
    linarith
  · obtain ⟨rfl, k'⟩ := final _ ((G t).pos.trans (G t).lt) k
    linarith

/-! ### `rg ≤ re` and the common stretch -/

/-- The chart of the alternative chord is continuous up to the line. -/
private theorem far_cont (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀)
    (hs : HalfFlanks x) : ContinuousOn (midF J₁ κ Φ (trim J₀ J₁ κ x)) (closure half) := by
  have hn := h.normal x ok hs
  exact (extended_dilation (Real.exp_pos (-midS J₁ κ (trim J₀ J₁ κ x))) (trimU_subset J₀ J₁ κ x₀ (R (trim J₀ J₁ κ x)) _) hn.1
    (isRegion_dilation (Real.exp_pos _) hn.1.1.2.1)).2

/-- The side of the alternative chord ends in the closed cap. -/
theorem far_reach (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) :
    ∀ᶠ r in atTop, midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farCap J₁ x := by
  have hn := h.normal x ok hs
  have goal : midF J₁ κ Φ (trim J₀ J₁ κ x) pole = J₁.e.turn (pt 0) :=
    (farAlt_start_goal (J₀ := J₀) (J₁ := J₁) (κ := κ) (ρ := ρ) (q₀ := r₀) (r₁ := r₁) (N := 0) (R := R (trim J₀ J₁ κ x)) (Φ := Φ) ok hn).2
  have hcl : ∀ r : ℝ, realPt (s.sign * r) ∈ closure half := fun r => N2_9.pt_mem_closure_half (by simp)
  have lim : Tendsto (fun r : ℝ => realPt (s.sign * r)) atTop (𝓝 pole) := by
    have h1 : Tendsto (fun r : ℝ => ((s.sign * r : ℝ) : ℂ)) atTop (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_abs_atTop_atTop.congr fun r => ?_
      have : |s.sign| = 1 := by cases s <;> simp [Side.sign]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, this, one_mul]
    exact OnePoint.tendsto_coe_infty.comp h1
  have hp : (pole : Sph) ∈ closure half := isClosed_closure.mem_of_tendsto lim (Eventually.of_forall hcl)
  have t : Tendsto (fun r : ℝ => midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r))) atTop (𝓝 (J₁.e.turn (pt 0))) := by
    rw [← goal]
    exact (far_cont h ok hs pole hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨lim, Eventually.of_forall hcl⟩)
  have mem : J₁.e.turn (pt 0) ∈ J₁.e.near (x.D₁ - 9 / 2 * J₁.L) := Or.inl (turn_turn_zero J₁.e)
  have op : IsOpen (J₁.e.near (x.D₁ - 9 / 2 * J₁.L)) := by
    have := (isOpen_nearFam J₁.e 0).preimage (Continuous.prodMk (continuous_const (y := x.D₁ - 9 / 2 * J₁.L)) (continuous_id (X := Sph)))
    simpa using this
  exact (t.eventually (op.mem_nhds mem)).mono fun r hr => subset_closure hr

theorem far_le (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) (rg : ℝ) :
    rg ≤ farRe J₀ J₁ κ Φ x s rg := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (far_reach E hκ₀ hroom h ok hs s)
  exact le_csInf ⟨max a rg, le_max_right _ _, ha _ (le_max_left _ _)⟩ fun r hr => hr.1

/-- The common stretch is on the closure of the capped part, and near it the chart of the alternative chord is in the capped part. -/
theorem far_stretch (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (G : FarGate J₀ J₁ κ phys Φ x s rg) :
    ∀ r, rg < r → r < farRe J₀ J₁ κ Φ x s rg →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farCap J₁ x ∧
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ closure (capPart J₀ J₁ κ phys x) ∧
      ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)), midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x := by
  intro r h1 h2
  have fc := far_cont h ok hs
  set re := farRe J₀ J₁ κ Φ x s rg with hre
  have nocap : ∀ r, rg < r → r < re → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ farCap J₁ x := by
    intro r h1 h2 hc
    have : re ≤ r := csInf_le ⟨rg, fun a ha => ha.1⟩ ⟨h1.le, hc⟩
    linarith
  have hcl : ∀ r : ℝ, realPt (s.sign * r) ∈ closure half := fun r => N2_9.pt_mem_closure_half (by simp)
  have rc : Continuous (fun r : ℝ => realPt (s.sign * r)) :=
    OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))
  have pc : Continuous (fun r : ℝ => midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r))) := fc.comp_continuous rc hcl
  set u : Set ℝ := {r | ∀ᶠ w in 𝓝[half] (realPt (s.sign * r)), midF J₁ κ Φ (trim J₀ J₁ κ x) w ∈ capPart J₀ J₁ κ phys x}
    with hu
  have uo : IsOpen u := by
    refine isOpen_iff_mem_nhds.2 fun a ha => ?_
    have h3 := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 ha)
    obtain ⟨O, hO, Oo, hOa⟩ := h3
    refine Filter.mem_of_superset ((Oo.preimage rc).mem_nhds hOa) fun b hb => ?_
    exact eventually_nhdsWithin_iff.2 (Filter.mem_of_superset (Oo.mem_nhds hb) fun w hw => hO w hw)
  have sub : u ⊆ (fun r : ℝ => midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r))) ⁻¹' closure (capPart J₀ J₁ κ phys x) := by
    intro a ha
    have : (𝓝[half] (realPt (s.sign * a))).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl a)
    exact mem_closure_of_tendsto ((fc _ (hcl a)).mono_left (nhdsWithin_mono _ subset_closure)) ha
  have key : Ioo rg re ⊆ u := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset uo ?_ ?_
    · have ev : ∀ᶠ a in 𝓝[>] rg, a ∈ Ioo rg re ∩ u := by
        filter_upwards [G.near, Ioo_mem_nhdsGT (h1.trans h2)] with a ha hb using ⟨hb, ha⟩
      exact ev.exists
    · rintro a ⟨ha, hb⟩
      have hc := closure_minimal sub (isClosed_closure.preimage pc) ha
      exact mem_capPart_of_closure E hκ₀ hroom h ok hs _ (G.moved a hb.1) hc (G.offGate a hb.1 (nocap a hb.1 hb.2) hc)
        (nocap a hb.1 hb.2)
  exact ⟨nocap r h1 h2, sub (key ⟨h1, h2⟩), key ⟨h1, h2⟩⟩

/-- Off the path so far. -/
theorem far_off_past (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (G : FarGate J₀ J₁ κ phys Φ x s rg) :
    ∃ F' : Finset ℝ, ∀ r, rg < r → r < farRe J₀ J₁ κ Φ x s rg → r ∉ F' →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∉ x.P.trace := by
  refine ⟨∅, fun r h1 h2 _ hP => ?_⟩
  obtain ⟨-, hc, -⟩ := far_stretch E hκ₀ hroom h ok hs G r h1 h2
  obtain ⟨-, -, -, hsub, -⟩ := cap_facts E hκ₀ hroom h ok hs (closure_nonempty_iff.1 ⟨_, hc⟩)
  exact G.moved r h1 ((h.gates x ok hs).pathOnly ⟨closure_mono hsub hc, hP⟩)

/-! ### Beyond `re`, and `U` -/

/-- Open: after `re` the side of the alternative chord is in the window of the far end. -/
def FarBeyondStep : Prop :=
  ∀ {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
    {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {rg : ℝ},
  MidChord.Ends J₀ J₁ → J₀.allows κ → J₀.LabelRoom κ → TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → FarGate J₀ J₁ κ phys Φ x s rg →
    ∀ r, farRe J₀ J₁ κ Φ x s rg < r → midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farWin J₁ (trim J₀ J₁ κ x)

theorem far_mark (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) :
    0 < farU J₁ x s ∧ x.d.f (realPt (s.sign * farU J₁ x s)) ∈ farWin J₁ (trim J₀ J₁ κ x) := far_mark_raw E ok s

theorem far_mark_le (E : MidChord.Ends J₀ J₁) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x) (s : Side) :
    ∀ w, 0 ≤ w → x.d.f (realPt (s.sign * w)) ∉ farCap J₁ x → w ≤ farU J₁ x s := far_mark_le_raw ok s

/-! ### Seen through `c`, and the flank clause -/

/-- Open: the common stretch is seen through `c` from both chords, off finitely many times. -/
def FarSeenStep : Prop :=
  ∀ {J₀ J₁ : Junction} {κ : Shape} {r₀ r₁ : Side → ℝ} {ρ : Side → Sph → ℝ} {N₀ : ℕ} {B₀ : ℝ}
    {phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph} {W : (ℝ × ℝ) × Key → Fin 2 → ℂ → Sph} {x₀ x : MidChord}
    {R : MidRec → Curve} {Φ : MidRec → SphereMap} {s : Side} {c : SphereMap} {V : Region} {rc rg : ℝ} {F : Finset ℝ},
  MidChord.Ends J₀ J₁ → J₀.allows κ → J₀.LabelRoom κ → TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x → CompletionArc J₀ J₁ κ R x → FirstChartAt J₀ J₁ κ phys Φ x s c V →
    FarGate J₀ J₁ κ phys Φ x s rg → NearSideAt J₀ J₁ κ phys Φ x s rc rg F →
    ∃ F' : Finset ℝ, ∀ r, rg < r → r < farRe J₀ J₁ κ Φ x s rg → r ∉ F' →
      ∃ t w : ℝ, 0 < t ∧ 0 < w ∧ Seen c (midF J₁ κ Φ (trim J₀ J₁ κ x)) (s.sign * t) (s.sign * r) ∧
        Seen c x.d.f (s.sign * t) (s.sign * w)

theorem far_flank (E : MidChord.Ends J₀ J₁) (hκ₀ : J₀.allows κ) (hroom : J₀.LabelRoom κ)
    (h : TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ) (ok : x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀) (hs : HalfFlanks x)
    (hg : GateNear J₀ J₁ κ phys x) (G : FarGate J₀ J₁ κ phys Φ x s rg) :
    ∃ F' : Finset ℝ, ∀ r, rg < r → r < farRe J₀ J₁ κ Φ x s rg → r ∉ F' →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, (x.c t).trace →
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ farWin J₁ (trim J₀ J₁ κ x) ∨
      midF J₁ κ Φ (trim J₀ J₁ κ x) (realPt (s.sign * r)) ∈ ⋃ t, ((trim J₀ J₁ κ x).2.1 t).trace := far_flank_of_stretch E h ok hs s rg _ fun r a b =>
    have k := far_stretch E hκ₀ hroom h ok hs G r a b
    ⟨k.1, k.2.1⟩

/-! ### The assembly -/

theorem trimFarSideStep_of_parts {κ : Shape} (hfar : TrimAltFarStep κ) (hbeyond : FarBeyondStep) (hseen : FarSeenStep) :
    TrimFarSideStep κ := by
  intro J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room phys W x₀ R Φ setup x ok hs hg arc foot s c V first rc rg F near
  have G := farGate_of_near hE hκ₀ hκ₁ room setup ok hs hg arc foot
    (hfar J₀ J₁ hE hκ₀ hκ₁ r₀ r₁ hr₀ hr₁ ρ hρ N₀ B₀ room 0 phys W x₀ R Φ setup x ok hs) first near
  obtain ⟨F₁, h1⟩ := far_off_past hE hκ₀ room setup ok hs G
  obtain ⟨F₂, h2⟩ := hseen hE hκ₀ room setup ok hs arc first G near
  obtain ⟨F₃, h3⟩ := far_flank hE hκ₀ room setup ok hs hg G
  have U := far_mark (κ := κ) hE ok hs s
  refine ⟨farRe J₀ J₁ κ Φ x s rg, farU J₁ x s, F₁ ∪ F₂ ∪ F₃, far_le hE hκ₀ room setup ok hs s rg, fun r a b f => ?_,
    fun r a _ => hbeyond hE hκ₀ room setup ok hs G r a, U.1, U.2⟩
  simp only [Finset.mem_union, not_or] at f
  obtain ⟨off, clos, -⟩ := far_stretch hE hκ₀ room setup ok hs G r a b
  refine ⟨h1 r a b f.1.1, G.moved r a, h3 r a b f.2, ?_⟩
  obtain ⟨t, w, t0, w0, sa, sd⟩ := h2 r a b f.1.2
  refine ⟨t, w, t0, w0, far_mark_le hE ok hs s w w0.le ?_, sa, sd⟩
  -- the two readings of the same point of `c`
  obtain ⟨hc, -, ha, Vh, capV, -⟩ := first
  have hd := ok.good
  have capd : capPart J₀ J₁ κ phys x ⊆ x.d.region := (connectedComponentIn_subset _ _).trans sdiff_subset
  obtain ⟨F1, -, -, -, k1⟩ := seen_change hc ha Vh capV
  obtain ⟨F2, -, -, -, k2⟩ := seen_change hc hd.2.1 hd.2.2 capd
  rw [(k2 _ _ sd).2, ← (k1 _ _ sa).2]
  exact off

end IGBlueprint.Lib.N11_4
