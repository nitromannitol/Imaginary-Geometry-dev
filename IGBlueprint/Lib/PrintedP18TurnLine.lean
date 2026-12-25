import IGBlueprint.Lib.PrintedP18TurnRay
import IGBlueprint.Lib.P4R1DKnown
import IGBlueprint.Lib.N27_4FinClock

/-!
# Two boundary lines with the same points up to a stop

A boundary line is read on the clock of its completed trace, which depends on the whole line. Two lines from
one real point which agree up to a stop are therefore compared with a change of clock (`reclock_line`). The
arguments of their directed secants are the same, since both are principal from the start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18Turn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_4Fin IGBlueprint.Lib.N27_1Fin

/-- The pairs of ordered times of an interval form a convex set. -/
theorem secantDomain_convex {S : Set ℝ} (hS : Convex ℝ S) : Convex ℝ (secantDomain S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨hS hx.1 hy.1 ha hb hab, hS hx.2.1 hy.2.1 ha hb hab, ?_⟩
  change a * x.1 + b * y.1 < a * x.2 + b * y.2
  have h1 := hx.2.2
  have h2 := hy.2.2
  rcases eq_or_lt_of_le ha with h | h
  · have hb' : b = 1 := by linarith
    subst hb'; rw [← h]; linarith
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 h) (mul_le_mul_of_nonneg_left h2.le hb)

/-- The times of a line before the stop `s`, on the clock of its passage. -/
def upTo (τ : ℝ → ℝ≥0) (s : ℝ≥0∞) : Set ℝ := {u | u ∈ Ioo (0 : ℝ) 1 ∧ (τ u : ℝ≥0∞) < s}

/-- **Two lines which agree up to a stop** have the same directed secants there, on their own clocks. -/
theorem reclock_line {a a' : Passage} {Γ Γ' : ℝ≥0 → ℂ} {ζ ζ' : ℝ≥0∞} {τ τ' : ℝ → ℝ≥0}
    (h : Rides a Γ ζ τ) (h' : Rides a' Γ' ζ' τ') (hoff : a'.offset = a.offset) {s : ℝ≥0∞}
    (hs : s ≤ ζ) (hs' : s ≤ ζ') (he : ∀ t : ℝ≥0, (t : ℝ≥0∞) < s → Γ' t = Γ t) :
    ∃ g : ℝ → ℝ, Reclock a a' (upTo τ s) g 0 := by
  have hex : ∀ u : ℝ, ∃ v : ℝ, u ∈ Ico (0 : ℝ) 1 → (τ u : ℝ≥0∞) < s → v ∈ Ico (0 : ℝ) 1 ∧ τ' v = τ u := by
    intro u
    by_cases hu : u ∈ Ico (0 : ℝ) 1 ∧ (τ u : ℝ≥0∞) < s
    · obtain ⟨v, hv, e⟩ := h'.surj (τ u) (hu.2.trans_le hs')
      exact ⟨v, fun _ _ => ⟨hv, e⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hu⟩
  choose g hg using hex
  -- the same times with the start
  set S : Set ℝ := {u | u ∈ Ico (0 : ℝ) 1 ∧ (τ u : ℝ≥0∞) < s} with hSd
  have hsub : upTo τ s ⊆ S := fun u hu => ⟨Ioo_subset_Ico_self hu.1, hu.2⟩
  have hgm : ∀ u ∈ S, g u ∈ Ico (0 : ℝ) 1 := fun u hu => (hg u hu.1 hu.2).1
  have hgt : ∀ u ∈ S, τ' (g u) = τ u := fun u hu => (hg u hu.1 hu.2).2
  have hmono : StrictMonoOn g S := fun u hu w hw huw => by
    refine (h'.mono.lt_iff_lt (hgm u hu) (hgm w hw)).1 ?_
    rw [hgt u hu, hgt w hw]
    exact h.mono hu.1 hw.1 huw
  have hlow : ∀ u ∈ S, ∀ w, 0 ≤ w → w ≤ u → w ∈ S := fun u hu w h0 hw => by
    have hw1 : w ∈ Ico (0 : ℝ) 1 := ⟨h0, hw.trans_lt hu.1.2⟩
    exact ⟨hw1, (ENNReal.coe_le_coe.2 ((h.mono.le_iff_le hw1 hu.1).2 hw)).trans_lt hu.2⟩
  have hSo : S.OrdConnected := ⟨fun u hu w hw x hx => hlow w hw x (hu.1.1.trans hx.1) hx.2⟩
  have hSi : (g '' S).OrdConnected := by
    refine ⟨?_⟩
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩ x hx
    have hx1 : x ∈ Ico (0 : ℝ) 1 := ⟨(hgm u hu).1.trans hx.1, hx.2.trans_lt (hgm w hw).2⟩
    have h1 : (τ' x : ℝ≥0∞) < s := by
      refine lt_of_le_of_lt (ENNReal.coe_le_coe.2 ?_) hw.2
      rw [← hgt w hw]
      exact (h'.mono.le_iff_le hx1 (hgm w hw)).2 hx.2
    obtain ⟨v, hv, e⟩ := h.surj (τ' x) (h1.trans_le hs)
    have hvS : v ∈ S := ⟨hv, by rw [e]; exact h1⟩
    exact ⟨v, hvS, h'.mono.injOn (hgm v hvS) hx1 ((hgt v hvS).trans e)⟩
  have hcont : ContinuousOn g S := by
    have := hSo
    have := hSi
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtype_val.comp (hmono.orderIso g S).continuous
  have hpos : ∀ u ∈ S, a'.pos (g u) = a.pos u := fun u hu => by
    rw [h'.pos _ (hgm u hu), hgt u hu, h.pos u hu.1]
    exact he _ hu.2
  have hopen : IsOpen (upTo τ s) := by
    have h1 : ContinuousOn τ (Ioo 0 1) := h.cont.mono Ioo_subset_Ico_self
    have h2 : IsOpen {t : ℝ≥0 | (t : ℝ≥0∞) < s} := isOpen_Iio.preimage ENNReal.continuous_coe
    exact h1.isOpen_inter_preimage isOpen_Ioo h2
  have h01 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, one_pos⟩
  have hzero : ∀ u ∈ S, (0 : ℝ) ∈ S := fun u hu => hlow u hu 0 le_rfl hu.1.1
  have hg0 : (0 : ℝ) ∈ S → g 0 = 0 := fun h0 =>
    h'.mono.injOn (hgm 0 h0) h01 ((hgt 0 h0).trans (h.zero.trans h'.zero.symm))
  -- both arguments are lifts on a connected set which agree at the start
  have harg : ∀ p ∈ secantDomain S, a'.arg (g p.1) (g p.2) = a.arg p.1 p.2 := by
    intro p hp
    have h0 := hzero _ hp.1
    have hp2 : 0 < p.2 := hp.1.1.1.trans_lt hp.2.2
    have hsd : secantDomain S ⊆ secantDomain (Ico 0 1) := fun x hx => ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
    have hm : MapsTo (fun x : ℝ × ℝ => (g x.1, g x.2)) (secantDomain S) (secantDomain (Ico 0 1)) :=
      fun x hx => ⟨hgm _ hx.1, hgm _ hx.2.1, hmono hx.1 hx.2.1 hx.2.2⟩
    have hgc : ContinuousOn (fun x : ℝ × ℝ => (g x.1, g x.2)) (secantDomain S) :=
      (hcont.comp continuousOn_fst fun x hx => hx.1).prodMk
        (hcont.comp continuousOn_snd fun x hx => hx.2.1)
    refine lift_unique (secantDomain_convex hSo.convex).isPreconnected
      (a := fun x : ℝ × ℝ => a'.arg (g x.1) (g x.2)) (b := fun x => a.arg x.1 x.2)
      (w := fun x => a.pos x.2 - a.pos x.1) (h'.sec.1.comp hgc hm) (h.sec.1.mono hsd)
      (fun x hx => ?_) (fun x hx => h.sec.2 x (hsd hx)) (x₀ := ((0 : ℝ), p.2)) ⟨h0, hp.2.1, hp2⟩ ?_ p hp
    · have h1 := h'.sec.2 _ (hm hx)
      simp only [hpos _ hx.1, hpos _ hx.2.1] at h1
      exact h1
    · have h3 : 0 < g p.2 := by
        have := hmono h0 hp.2.1 hp2
        rwa [hg0 h0] at this
      have e0 := hpos 0 h0
      rw [hg0 h0] at e0
      show a'.arg (g 0) (g p.2) = a.arg 0 p.2
      rw [hg0 h0, h'.start _ ⟨h3, (hgm _ hp.2.1).2⟩, h.start _ ⟨hp2, hp.2.1.1.2⟩, hpos _ hp.2.1, e0]
  refine ⟨g, hopen, fun u hu => ?_, hcont.mono hsub, hmono.mono hsub, fun u hu => hpos u (hsub hu),
    fun u hu w hw huw => ?_, hoff⟩
  · rw [h'.I]
    have h1 := hmono (hzero _ (hsub hu)) (hsub hu) hu.1.1
    rw [hg0 (hzero _ (hsub hu))] at h1
    exact ⟨h1, (hgm u (hsub hu)).2⟩
  · rw [add_zero]
    exact harg (u, w) ⟨hsub hu, hsub hw, huw⟩

/-- A boundary flow line which moves rides on its path, almost surely. -/
theorem ae_rides {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k x φ : ℝ} (hk : flowing k) {b : Steps} {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x φ P h η ζ) :
    ∀ᵐ ω ∂P, ζ ω ≠ 0 →
      ∃ τ : ℝ → ℝ≥0, Rides (boundaryPassage k φ (completedTrace (η ω) (ζ ω))) (η ω) (ζ ω) τ := by
  filter_upwards [P4R1D.ae_line_facts hk hF] with ω hω hne
  obtain ⟨-, hx, him, hreg⟩ := hω
  obtain ⟨hr, hi, -⟩ := hreg hne
  have hle : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} ⊆ {t | (t : ℝ≥0∞) ≤ ζ ω} := fun t (ht : (t : ℝ≥0∞) < ζ ω) => ht.le
  exact rides_ct hr (hi.mono hle) (pos_iff_ne_zero.2 hne) (by rw [hx]; simp)
    (fun t ht => him t ht.le) k φ

end IGBlueprint.PrintedIV.P18Turn
