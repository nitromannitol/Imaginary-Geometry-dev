import IGBlueprint.Lib.PrintedP18RayExist
import IGBlueprint.Lib.PrintedP18RayAway
import IGBlueprint.Lib.PrintedP4RayContact
import IGBlueprint.Lib.N30_4FinCutRep

/-!
# IG IV, Theorem 1.8, last sentence for a line from inside: uniqueness is enough

`RayLastAway` is `RayLast` among the rays which do not return to their start. The line is such a ray, a
second flow line from its tip exists (`ae_fromTip_stop`), and the clause on the first contact follows from
uniqueness up to that time. So what is left is `RayUniqueAway`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV.P18

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N25_1Fin

variable {p q N : ℕ} {Ω : Type} [MeasurableSpace Ω]

/-- The trace of a regular ray is not at its start at a shown time. -/
theorem trace_ne {V : Window} {g : Ray} (hF : N28_2Fin.Fine V g) {v : ℝ}
    (hv : Ray.live V g v) : (Ray.atClock V g v).η v ≠ 0 := by
  have h : v ≤ Ray.endTime V g (sInf {n | v ≤ Ray.endTime V g n}) :=
    Nat.sInf_mem (s := {n | v ≤ Ray.endTime V g n}) hv
  change (g (sInf {n | v ≤ Ray.endTime V g n})).η (min v v) ≠ 0
  rw [min_self]
  exact ((hF.ord _).2.2 v h).1

/-- A line from inside does not make contact at its own start. If the contact time is shown, the
trace would be at its start then. If it is not shown, the ray leaves every level before it, and it
leaves a high level away from its start. -/
theorem contact_ne_start {k θ : ℝ} {z : ℂ} (hz : z ∈ H) {γ : Ray} {T : Set ℂ} {s τ : ℝ} {w : ℂ}
    (hr : Rg (.flow k 0 0) (around hWin z) γ) (hF : N28_2Fin.Fine (around hWin z) γ)
    (h : Contacts (Passage.ray hWin z γ k θ) T s τ w) : w ≠ z := by
  intro e
  obtain ⟨hsτ, hin, hlim, -⟩ := h
  rw [e] at hlim
  set V := around hWin z with hV
  have hpos : ∀ (n : ℕ) (t : ℝ), t ≤ Ray.endTime V γ n →
      (Passage.ray hWin z γ k θ).pos t = (γ n).η t + z := fun n t ht =>
    N27_5FinHR.ray_pos hF le_rfl ht
  have h0 : (0 : ℂ) ∈ points V := N25_6Fin.mem_around_hWin.2 (by rwa [zero_add])
  obtain ⟨i₀, hi₀⟩ : ∃ i, (0 : ℂ) ∈ points (exhauster V i) := by
    rw [← hF.cover] at h0
    exact mem_iUnion.1 h0
  have hmono : Monotone fun n => points (exhauster V n) :=
    monotone_nat_of_le_succ fun n => hF.walks.nested n
  have hf : Tendsto (fun v => (Passage.ray hWin z γ k θ).pos v - z) (𝓝[<] τ) (𝓝 0) := by
    simpa using hlim.sub_const z
  have hev : ∀ᶠ v in 𝓝[<] τ, (Passage.ray hWin z γ k θ).pos v - z ∈ points (exhauster V i₀)
      ∧ v ∈ Ioo s τ :=
    (hf.eventually ((exhauster V i₀).isOpen.mem_nhds hi₀)).and (Ioo_mem_nhdsLT hsτ)
  obtain ⟨a, haτ, ha⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hev
  by_cases hlive : ∃ n, τ ≤ Ray.endTime V γ n
  · obtain ⟨n, hn⟩ := hlive
    have hc : Tendsto (γ n).η (𝓝[<] τ) (𝓝 ((γ n).η τ)) :=
      ((hr.adm n).continuous_η.tendsto τ).mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (γ n).η (𝓝[<] τ) (𝓝 0) := by
      refine hf.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [hpos n v (le_of_lt (lt_of_lt_of_le hv hn)), add_sub_cancel_right]
    exact ((hF.ord n).2.2 τ hn).1 (tendsto_nhds_unique hc h1)
  · push Not at hlive
    obtain ⟨v, hv, hvτ⟩ := exists_between (max_lt haτ hsτ)
    have hvin := hin v ⟨((le_max_right a s).trans_lt hv).le, hvτ⟩
    obtain ⟨m, hm⟩ : Ray.live V γ v := hvin.1
    have hend : Monotone (Ray.endTime V γ) :=
      (strictMono_nat_of_lt_succ (N30_4FinCut.endTime_lt hr)).monotone
    set n := max m i₀ with hn
    have hu : Ray.endTime V γ n ∈ Ioo a τ :=
      ⟨(le_max_left a s).trans_lt (hv.trans_le (hm.trans (hend (le_max_left m i₀)))), hlive n⟩
    have h1 := (ha hu).1
    rw [hpos n _ le_rfl, add_sub_cancel_right] at h1
    exact (hF.walks.cons n).1.1 (hmono (le_max_right m i₀) h1)

/-- **The clause on the first contact** follows from uniqueness, for a regular ray. -/
theorem contact_of_away {k θ : ℝ} {z : ℂ} (hz : z ∈ H) {h : HField}
    {A : ℕ → Passage} {T Z : Set ℂ} {γ : Ray} {s : ℝ} (hr : Rg (.flow k 0 0) (around hWin z) γ)
    (hF : N28_2Fin.Fine (around hWin z) γ) (ho : OnlyRayAway k θ z h A T Z γ s) (Y : Ray)
    (τ τ' : ℝ) (w w' : ℂ) (hB : Contacts (Passage.ray hWin z γ k θ) T s τ w)
    (hY : Contacts (Passage.ray hWin z Y k θ) T s τ' w')
    (hall : ∀ t ∈ Ioo s τ', FromTipRayAway k θ z h A T Z γ Y s t) :
    w = w' ∧ SameToContact (Passage.ray hWin z γ k θ) (Passage.ray hWin z Y k θ) s τ τ' := by
  obtain ⟨t₀, ht₀⟩ := exists_between hY.1
  exact rayContact_of_facts k θ z h A T Z γ s Y τ τ' w w'
    (fun t ht free => (ho.1 t ht free).toFromTipRay)
    (fun t t₁ hy ht₁ free => ho.2 Y t t₁ { toFromTipRay := hy, away := (hall t₀ ht₀).away } ht₁ free)
    hB hY (fun t ht => (hall t ht).toFromTipRay)
    (fun v hv => trace_ne hF (hB.2.1 v hv).1) (contact_ne_start hz hr hF hB)

/-- There is no second flow line from the tip at time `s` off `T` which does not return. -/
def Lines.rayUniqueAway (S : Lines p q N Ω) (i : Fin q) (T : Set ℂ) (ω : Ω) (s : ℝ) : Prop :=
  ∀ (Y : Ray) (t t₁ : ℝ), S.rayFromAway i T ω s Y t → s < t₁ →
    (∀ v ∈ Icc s t₁, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ T) →
    SameUpTo (fun u => (S.ray i ω).piece s u)
      (fun u => (Passage.ray hWin (S.z i) Y S.k (S.θ i)).piece s u) s t₁ t

/-- What is left of `RayLastAway`: uniqueness, at the same times. -/
def RayUniqueAway (P : Measure Ω) (S : Lines p q N Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ i : Fin q,
    (∀ s, S.rayStop i ω s → s ∈ (S.ray i ω).I → (S.ray i ω).pos s ∉ S.others (.inr i) ω →
      S.rayUniqueAway i (S.others (.inr i) ω) ω s) ∧
    ((∀ j, S.ξ j = .inr i → S.ρ j ω = ⊥) →
      ∀ s : ℚ, (∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) →
        S.rayUniqueAway i (S.all ω) ω s)

/-- **Existence from a rational time**, for a line of which nothing is drawn. -/
theorem ae_fromTip_start (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) :
    ∀ᵐ ω ∂P, ∀ i : Fin q, (∀ j, S.ξ j = .inr i → S.ρ j ω = ⊥) →
      ∀ s : ℚ, (∀ v : ℝ, v ≤ s → v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) →
      ∀ t, (s : ℝ) < t → (∀ v ∈ Icc (s : ℝ) t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ S.all ω) →
      S.rayFrom i (S.all ω) ω s (S.γ i ω) t := by
  have h2 := ae_all_iff.2 fun i : Fin q => ae_all_iff.2 fun s : ℚ =>
    ae_fromTip_stop P (S.addStop i s) (addStop_legal S i s hS)
  filter_upwards [h2] with ω h4 i hnone s hs t hst hfree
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

/-- **Uniqueness is enough** for `RayLastAway`: the line does not return to its start, so it is in the
class, and the clause on the first contact follows. -/
theorem rayLastAway_of_unique (P : Measure Ω) [IsProbabilityMeasure P] (S : Lines p q N Ω)
    (hS : S.legal (fun _ x φ => BoundaryNarrow x φ) P) (hU : RayUniqueAway P S) :
    RayLastAway P S := by
  have hk : flowing S.k := hS.1
  have hb : S.b.valid := hS.2.1
  have hγ : ∀ i, RaySample (.proper hWin S.b.mean) (.flow S.k 0 0) P (S.z i) (S.θ i) S.h (S.γ i) :=
    hS.2.2.2.2.2.1
  have hreg : ∀ᵐ ω ∂P, ∀ i, Rg (.flow S.k 0 0) (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => N27_1Q10.ae_rg1 (N26_1Fin.flow_good S.k hk) (N43_1Fin.half_fits hb) (hγ i)
  have hfine : ∀ᵐ ω ∂P, ∀ i, N28_2Fin.Fine (around hWin (S.z i)) (S.γ i ω) :=
    ae_all_iff.2 fun i => ae_ray_fine hk hb (hγ i)
  filter_upwards [ae_fromTip_stop P S hS, ae_fromTip_start P S hS,
    ae_ray_start P S hk hb hγ, hreg, hfine, hU] with ω h1 h2 h3 h4 h5 h6 i
  have hz : S.z i ∈ H := (hγ i).1
  have away : ∀ v, Ray.live (around hWin (S.z i)) (S.γ i ω) v →
      (Ray.atClock (around hWin (S.z i)) (S.γ i ω) v).η v ≠ 0 := fun v hv =>
    trace_ne (h5 i) hv
  have both : ∀ (T : Set ℂ) (s : ℝ),
      (∀ t, s < t → (∀ v ∈ Icc s t, v ∈ (S.ray i ω).I ∧ (S.ray i ω).pos v ∉ T) →
        S.rayFrom i T ω s (S.γ i ω) t) → S.rayUniqueAway i T ω s → S.rayOnlyAway i T ω s := by
    intro T s hex hun
    have ho : OnlyRayAway S.k (S.θ i) (S.z i) (S.h ω) (S.helper (.inr i) ω) T (S.rest ω) (S.γ i ω) s :=
      ⟨fun t ht hf => { toFromTipRay := hex t ht hf, away := away }, hun⟩
    exact ⟨ho, fun Y τ τ' w w' hB hY hall =>
      contact_of_away hz (h4 i) (h5 i) ho Y τ τ' w w' hB hY hall⟩
  refine ⟨fun s hst hsI hsT => ?_, fun hnone => ⟨h3 i, fun s hs => ?_⟩⟩
  · exact both _ _ (h1 i s hst hsI hsT) ((h6 i).1 s hst hsI hsT)
  · exact both _ _ (h2 i hnone s hs) ((h6 i).2 hnone s hs)

end IGBlueprint.PrintedIV.P18
