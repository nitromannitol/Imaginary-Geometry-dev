import IGBlueprint.Lib.PrintedP18RunMax
import IGBlueprint.Lib.PrintedP18AddStop
import IGBlueprint.Lib.PrintedP4Full3TipHolds
import IGBlueprint.Lib.PrintedP4FullFollow
import IGBlueprint.Lib.PrintedP4FullTrace
import IGBlueprint.Lib.N27_5FinHRSec
import IGBlueprint.Lib.N27_1Q10All

/-!
# IG IV, Theorem 1.8, last sentence for a line from inside: existence

This is the part of `RayLast` which says that the line itself is a flow line of the conditional field
from its tip: at its last stop, and, if nothing of it is drawn, from every rational time before its
first contact. It is proved for gaps below `π` between the lines from the boundary, in any order of
the stops. `rayLast_of_alone` says what is left of `RayLast`: that there is no second such line, and
the clause on the first contact (`RayAlone`).

The case "nothing is drawn" is the case "last stop" after one more piece has been added to the list,
with the constant stop `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin
  IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N25_1Fin

variable {Ω : Type} [MeasurableSpace Ω] {p q N : ℕ}

theorem isClosed_seen2 (η : Fin p → Ω → ℝ≥0 → ℂ) (z : Fin q → ℂ) (γ : Fin q → Ω → Ray) (k : ℝ)
    (θ : Fin q → ℝ) (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal)
    (j : Fin N) (ω : Ω) : IsClosed (seen2 η z γ k θ ξ σ ρ j ω) := by
  unfold seen2
  rcases ξ j with i | i
  · exact isClosed_closure
  · simp only [Sum.elim_inr]
    split_ifs
    exacts [isClosed_closure, isClosed_empty, isClosed_closure]

/-- **The last stop.** The line itself is a flow line of the conditional field from its tip. -/
theorem ae_fromTip_stop (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) :
    ∀ᵐ ω ∂P, ∀ (i : Fin q) (s : ℝ), S.rayStop i ω s → s ∈ (S.ray i ω).I →
      (S.ray i ω).pos s ∉ S.others (.inr i) ω → ∀ t, s < t →
      (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.others (.inr i) ω) →
      S.rayFrom i (S.others (.inr i) ω) ω s (S.γ i ω) t := by
  obtain ⟨σ', ρ', H₀, hρ', hrest, hothers⟩ := exists_full2_runMax P S hS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hzs, hC⟩ := id hS
  have htip := full2_tip_holds P H₀
  have hfol := full_follows_ray P S.k S.b S.h H₀.hk H₀.hb H₀.hh H₀.hlaw S.φ S.z S.θ S.γ H₀.hγ S.ξ
    (fun j ω => (ρ' j ω).toReal) (fun j ω => seen2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' j ω)
    (fun j ω => isClosed_seen2 _ _ _ _ _ _ _ _ j ω) S.zs S.C hzs hC
  have hreg : ∀ᵐ ω ∂P, ∀ i, Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k H₀.hk) (N43_1Fin.half_fits H₀.hb)
      (H₀.hγ i)
  filter_upwards [htip, hfol, hreg] with ω h1 h2 h3 i s hstop hsI hsT t hst hfree
  obtain ⟨⟨j, hj, hρj⟩, hmax⟩ := hstop
  -- the last piece of the line
  have hne : (Finset.univ.filter fun l => S.ξ l = .inr i).Nonempty := ⟨j, by simpa using hj⟩
  obtain ⟨J, hJ, hJlast⟩ : ∃ J, S.ξ J = .inr i ∧ ∀ l, S.ξ l = .inr i → l ≤ J :=
    ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2,
      fun l hl => Finset.le_max' _ l (by simpa using hl)⟩
  have hρJ : ρ' J ω = (s : EReal) := by
    rw [hρ']
    refine le_antisymm (Finset.sup_le fun l hl => hmax l ((mem_upTo.1 hl).2.trans hJ)) ?_
    rw [← hρj]
    exact Finset.le_sup (f := fun l => S.ρ l ω) (mem_upTo.2 ⟨hJlast j hj, hj.trans hJ.symm⟩)
  have htr : (ρ' J ω).toReal = s := by rw [hρJ]; exact EReal.toReal_coe s
  have hlast : ∀ l, S.ξ l = S.ξ J → l ≤ J := fun l hl => hJlast l (hl.trans hJ)
  have hoth : others2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' J ω = S.others (.inr i) ω := by
    rw [hothers, hJ]
  have germ := h1 J i hJ hlast s hρJ hsI (by rw [hoth]; exact hsT)
  rw [hoth, hrest] at germ
  refine ⟨hst, h3 i, fun _ _ => rfl, hfree, germ, fun v hsv hvt => ?_⟩
  have hset : ∀ m, S.ξ m = .inr i → seen2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' m ω
      = raySet (S.z i) (S.γ i) S.k (S.θ i) (ρ' m ω) ω := fun m hm => by
    unfold seen2 raySet
    rw [hm]
    rfl
  have hown : seen2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' J ω
      = raySeen (S.z i) (S.γ i) S.k (S.θ i) (fun ω => (ρ' J ω).toReal) ω := by
    unfold seen2
    rw [hJ]
    simp only [Sum.elim_inr]
    rw [ite_eq_right (by rw [hρJ]; exact EReal.coe_ne_top s),
      ite_eq_right (by rw [hρJ]; exact EReal.coe_ne_bot s)]
  have hsub : ∀ l, S.ξ l = S.ξ J → seen2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' l ω
      ⊆ seen2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' J ω := fun l hl => by
    rw [hset l (hl.trans hJ), hset J hJ]
    apply raySet_mono
    rw [hρ', hρ']
    exact Finset.sup_mono (upTo_mono (hlast l hl) hl)
  obtain ⟨n, a, c, ha, hav, hvc, hI, hoff, hjoin⟩ := h2 J i hJ hown hsub v
    (show (ρ' J ω).toReal < v by rw [htr]; exact hsv) (fun w hw => by
      have hw' : w ∈ Ioc s v := htr ▸ hw
      have := hfree w ⟨hw'.1.le, hw'.2.trans hvt.le⟩
      refine ⟨this.1, ?_⟩
      show _ ∉ others2 S.η S.z S.γ S.k S.θ S.ξ σ' ρ' J ω
      rw [hoth]
      exact this.2)
  refine ⟨n, a, c, htr ▸ ha, hav, hvc, hI, fun u hu => ?_, ?_⟩
  · rw [← hoth]
    exact hoff u hu
  · rw [hJ] at hjoin
    rw [← hrest ω]
    exact hjoin

/-- A line which does not start on the drawn set is off it for some time. -/
theorem ae_ray_start (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hk : flowing S.k) (hb : S.b.valid)
    (hγ : ∀ i, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.z i) (S.θ i) S.h (S.γ i)) :
    ∀ᵐ ω ∂P, ∀ i, S.z i ∉ S.all ω →
      ∃ s : ℚ, ∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω := by
  have hF : ∀ᵐ ω ∂P, ∀ i, N28_2Fin.Fine (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i)
  filter_upwards [hF] with ω hF i hz
  have hcl : IsClosed (S.all ω) := isClosed_iUnion_of_finite fun j =>
    isClosed_seen2 S.η S.z S.γ S.k S.θ S.ξ S.σ S.ρ j ω
  have h1 : Tendsto (fun v => (S.γ i ω 0).η v + S.z i) atBot (𝓝 (S.z i)) := by
    simpa using ((hF i).walks.geo 0).1.add_const (S.z i)
  have hlim : Tendsto (S.ray i ω).pos atBot (𝓝 (S.z i)) := by
    refine h1.congr' ?_
    filter_upwards [Iic_mem_atBot (Ray.endTime (around hWin (S.z i)) (S.γ i ω) 0)] with v hv
    exact (N27_5FinHR.ray_pos (hF i) le_rfl hv).symm
  have hmem : ∀ᶠ v in atBot, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω := by
    have h2 : ∀ᶠ v in atBot, (S.ray i ω).pos v ∈ (S.all ω)ᶜ :=
      hlim.eventually (hcl.isOpen_compl.mem_nhds hz)
    filter_upwards [h2, Iic_mem_atBot (Ray.endTime (around hWin (S.z i)) (S.γ i ω) 0)] with v h hv
    exact ⟨⟨0, hv⟩, h⟩
  obtain ⟨a, ha⟩ := eventually_atBot.1 hmem
  obtain ⟨s, hs⟩ := exists_rat_lt a
  exact ⟨s, fun v hv => ha v (hv.trans hs.le)⟩

/-- There is no second flow line from the tip at time `s` off `T`, and the clause on the first
contact holds: what `rayOnly` asks beyond existence. -/
def Lines.rayAlone (S : Lines p q N Ω) (i : Fin q) (T : Set ℂ) (ω : Ω) (s : ℝ) : Prop :=
  (∀ (Y : Ray) (t t₁ : ℝ), S.rayFrom i T ω s Y t → s < t₁ →
    (∀ v ∈ Icc s t₁, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ T) →
    SameUpTo (fun u => (S.ray i ω).piece s u)
      (fun u => (Passage.ray hWin (S.z i) Y S.k (S.θ i)).piece s u) s t₁ t) ∧
  ∀ (Y : Ray) (τ τ' : ℝ) (w w' : ℂ),
    Contacts (S.ray i ω) T s τ w → Contacts (Passage.ray hWin (S.z i) Y S.k (S.θ i)) T s τ' w' →
    (∀ t ∈ Ioo s τ', S.rayFrom i T ω s Y t) →
    w = w' ∧ SameToContact (S.ray i ω) (Passage.ray hWin (S.z i) Y S.k (S.θ i)) s τ τ'

/-- What is left of `RayLast`, at the same times. -/
def RayAlone (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ i : Fin q,
    (∀ s, S.rayStop i ω s → s ∈ (S.ray i ω).I → (S.ray i ω).pos s ∉ S.others (.inr i) ω →
      S.rayAlone i (S.others (.inr i) ω) ω s) ∧
    ((∀ j, S.ξ j = .inr i → S.ρ j ω = ⊥) →
      ∀ s : ℚ, (∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) →
        S.rayAlone i (S.all ω) ω s)

/-- **`RayLast` up to uniqueness and contact**: existence is proved. -/
theorem rayLast_of_alone (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) (hA : RayAlone P S) : RayLast P S := by
  have h2 := ae_all_iff.2 fun i : Fin q => ae_all_iff.2 fun s : ℚ =>
    ae_fromTip_stop P (S.addStop i s) (addStop_legal S i s hS)
  filter_upwards [ae_fromTip_stop P S hS,
    ae_ray_start P S hS.1 hS.2.1 hS.2.2.2.2.2.1, h2, hA] with ω h1 h3 h4 h5 i
  refine ⟨fun s hst hsI hsT => ?_, fun hnone => ⟨h3 i, fun s hs => ?_⟩⟩
  · have al := (h5 i).1 s hst hsI hsT
    exact ⟨⟨fun t ht hfree => h1 i s hst hsI hsT t ht hfree, al.1⟩, al.2⟩
  · have al := (h5 i).2 hnone s hs
    refine ⟨⟨fun t hst hfree => ?_, al.1⟩, al.2⟩
    have hoth : S.others (.inr i) ω = S.all ω := by
      refine Subset.antisymm (iUnion₂_subset fun l _ => subset_iUnion (fun l => S.seen l ω) l)
        (iUnion_subset fun l x hx => ?_)
      by_cases hl : S.ξ l = .inr i
      · have he : S.seen l ω = ∅ := by
          unfold Lines.seen
          rw [hl]
          simp only [Sum.elim_inr, hnone l hl]
          simp
        rw [he] at hx
        exact hx.elim
      · exact mem_iUnion₂.2 ⟨l, hl, hx⟩
    have hstop : (S.addStop i s).rayStop i ω s := by
      refine ⟨⟨Fin.last N, by simp [Lines.addStop], by simp [Lines.addStop]⟩, fun l => ?_⟩
      induction l using Fin.lastCases with
      | last => intro _; simp [Lines.addStop]
      | cast l =>
        intro hl
        simp only [Lines.addStop, Fin.snoc_castSucc] at hl ⊢
        rw [hnone l hl]
        exact bot_le
    have e := addStop_others S i s ω
    have key := h4 i s i s hstop (hs s le_rfl).1 (by rw [e, hoth]; exact (hs s le_rfl).2) t hst
      (by rw [e, hoth]; exact hfree)
    rw [e, hoth] at key
    exact fromTipRay_mono_rest (addStop_rest_subset S i s ω) key

end IGBlueprint.PrintedIV.P18
