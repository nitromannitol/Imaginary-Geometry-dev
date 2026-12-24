import IGBlueprint.Lib.PrintedP4Full3Read
import IGBlueprint.Lib.PrintedP4UMFValues

/-!
# Values of the mean with stops in `[-∞, ∞]`

The record says which interior stops give the empty set, so the complement of all the traces is a
measurable function of the record. An empty stop is read as the single point from which its line
starts; this point is left out of the union.
-/

set_option autoImplicit false
-- the hypotheses keep the names they have in the theorems
set_option linter.unusedVariables false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Relation
open scoped Classical NNReal ENNReal Real
open IGBlueprint.Lib.N30_2Fin IGBlueprint.Lib.N25_2 IGBlueprint.Lib.N42_1Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N62_8Fin LQGMetric
open SupercriticalConformalCovariance (IsConformalBijection)

namespace IGBlueprint.PrintedIV

open InteractingSLE

variable {p q N : ℕ}

/-! ## The record of version 1 inside the record -/

/-- One piece of the record as a piece of the record with real stops. -/
def toStop (r : Rec2 N) : StopVals N := fun j =>
  Sum.elim (fun s => .inl s) (fun e => .inr (e.1.toReal, e.2)) (r j)

theorem measurable_toStop : Measurable (toStop (N := N)) :=
  measurable_pi_iff.2 fun j => (measurable_inl.sumElim
    (measurable_inr.comp ((measurable_ereal_toReal.comp measurable_fst).prodMk measurable_snd))).comp
    (measurable_pi_apply j)

/-- Stop `j` of the record is not the empty one. -/
def live2 (r : Rec2 N) (j : Fin N) : Prop := ∀ e, r j = .inr e → e.1 ≠ ⊥

theorem measurableSet_live2 (j : Fin N) : MeasurableSet {r : Rec2 N | live2 r j} := by
  have hb : MeasurableSet {e : EReal × (ℚ → ℂ) | e.1 = ⊥} :=
    measurable_fst (measurableSet_singleton _)
  have e : {r : Rec2 N | live2 r j} = ((fun r : Rec2 N => r j) ⁻¹' (Sum.inr '' {e | e.1 = ⊥}))ᶜ := by
    ext r
    constructor
    · rintro h ⟨a, ha, he⟩
      exact h a he.symm ha
    · exact fun h a ha hbot => h ⟨a, hbot, ha.symm⟩
  rw [e]
  exact ((measurable_pi_apply j) (measurableSet_inr_image.2 hb)).compl

/-- The complement in the half plane of the sets of the record which are not empty. -/
def rest2Of (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (r : Rec2 N) : Set ℂ :=
  H \ ⋃ j, ⋃ (_ : live2 r j), recSet z ξ j (toStop r)

theorem rest2Of_open (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (r : Rec2 N) :
    IsOpen (rest2Of z ξ r) ∧ rest2Of z ξ r ⊆ H :=
  ⟨(isOpen_lt continuous_const Complex.continuous_im).sdiff
    (isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite fun _ => isClosed_closure),
    sdiff_subset⟩

theorem measurable_gc_rest2Of (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q) (φ : HTest) :
    Measurable fun r => IGBlueprint.Lib.N42_1Fin.gc (rest2Of z ξ r) φ φ := by
  set pat : Rec2 N → Fin N → Bool := fun r j => decide (live2 r j) with hpat
  have hpm : Measurable pat := measurable_pi_iff.2 fun j => by
    refine measurable_to_countable' fun a => ?_
    cases a
    · have e : (fun r => pat r j) ⁻¹' {false} = {r : Rec2 N | live2 r j}ᶜ := by
        ext r; simp [hpat]
      rw [e]; exact (measurableSet_live2 j).compl
    · have e : (fun r => pat r j) ⁻¹' {true} = {r : Rec2 N | live2 r j} := by
        ext r; simp [hpat]
      rw [e]; exact measurableSet_live2 j
  let E := fun a : Fin N → Bool => (Fintype.equivFin {j : Fin N // a j = true}).symm
  set F : (Fin N → Bool) → Rec2 N → ℝ := fun a r =>
    IGBlueprint.Lib.N42_1Fin.gc (recRest z (fun i => ξ (E a i).1) (fun i => toStop r (E a i).1)) φ φ
    with hF
  have hFm : ∀ a, Measurable (F a) := fun a =>
    (measurable_gc_recRest z (fun i => ξ (E a i).1) φ).comp
      (measurable_pi_iff.2 fun i => (measurable_pi_apply (E a i).1).comp measurable_toStop)
  have hFe : ∀ a r, pat r = a → recRest z (fun i => ξ (E a i).1) (fun i => toStop r (E a i).1)
      = rest2Of z ξ r := by
    intro a r ha
    have hl : ∀ j, a j = true ↔ live2 r j := fun j => by rw [← ha]; simp [hpat]
    unfold recRest rest2Of
    congr 1
    apply Subset.antisymm
    · refine iUnion_subset fun i => ?_
      exact fun w hw => mem_iUnion.2 ⟨(E a i).1, mem_iUnion.2 ⟨(hl _).1 (E a i).2, hw⟩⟩
    · refine iUnion_subset fun j => iUnion_subset fun hj => ?_
      intro w hw
      refine mem_iUnion.2 ⟨(E a).symm ⟨j, (hl j).2 hj⟩, ?_⟩
      have e : (E a ((E a).symm ⟨j, (hl j).2 hj⟩)).1 = j := by rw [(E a).apply_symm_apply]
      change w ∈ closure (range (recPts z ξ (toStop r) (E a ((E a).symm ⟨j, (hl j).2 hj⟩)).1))
      rw [e]
      exact hw
  have e : (fun r => IGBlueprint.Lib.N42_1Fin.gc (rest2Of z ξ r) φ φ)
      = fun r => ∑ a, if pat r = a then F a r else 0 := by
    funext r
    rw [Finset.sum_ite_eq Finset.univ (pat r) (fun a => F a r), ite_eq_left (Finset.mem_univ _)]
    simp only [hF]
    rw [hFe _ r rfl]
  rw [e]
  exact Finset.measurable_sum _ fun a _ =>
    Measurable.ite (hpm (measurableSet_singleton a)) (hFm a) measurable_const

/-! ## The noise in the charts -/

theorem ae_noise_zero2 {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hGm : G ≤ mΩ) {h M : Ω → HField} {V : Ω → Set ℂ} (hh : Measurable h)
    (hMm : Measurable M) (hmean : GreenGiven P G h M V) (z : Fin q → ℂ) (ξ : Fin N → Fin p ⊕ Fin q)
    {R : Ω → Rec2 N} (hR : Measurable R) (hRG : MeasurableSpace.comap R inferInstance ≤ G)
    (hV : ∀ᵐ ω ∂P, V ω = rest2Of z ξ (R ω)) (hgood : ∀ᵐ ω ∂P, toStop (R ω) ∈ recGood z ξ)
    (hline : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → (toStop (R ω) j).isLeft) :
    ∃ Gs : Fin N → Rec2 N → ℕ → ℕ → ℂ → ℂ,
      (∀ j r, CellMaps (recCut z ξ j (toStop r)) (Gs j r)) ∧
      ∀ᵐ ω ∂P, ∀ (j : Fin N) (c : ChartIdx), live2 (R ω) j →
        c.ok (chartSide ξ j) (recCut z ξ j (toStop (R ω))) (Gs j (R ω)) → chartUsed ξ j c →
        boundaryValue (pullAdd (hCap c.radius) (cutChart (Gs j (R ω)) c) (fun _ => 0) (h ω - M ω) : Fld (hCap c.radius))
          (Ioo (-((c.radius : ℝ) / 4)) ((c.radius : ℝ) / 4)) 0 := by
  set K : Fin N → Rec2 N → Set ℂ := fun j r => recCut z ξ j (toStop r) with hKdef
  have hKcl : ∀ j r, IsClosed (K j r) := fun j r => recCut_closed z ξ j (toStop r)
  have hKm : ∀ j (a : ℂ) (t : ℝ), MeasurableSet {r | Disjoint (closedBall a t) (K j r)} :=
    fun j a t => measurable_toStop (measurableSet_disjoint_recCut z ξ j a t)
  have hex : ∀ (j : Fin N) (k c : ℕ), ∃ F : Rec2 N → ℂ → ℂ,
      (∀ w ∈ ball (0 : ℂ) 1, Measurable fun r => F r w) ∧
      ∀ r ∈ cellOK (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) (K j),
        IsConformalBijection (F r) (ball 0 1) (cell (ratDiscCenter k) (ratDiscRadius k) (ratDiscCenter c) (K j r)) := by
    intro j k c
    obtain ⟨F, hF, hF'⟩ := exists_cell_map (K := K j) (hKcl j)
      (fun r => recCut_connected z ξ j (toStop r)) (hKm j) (ratDiscCenter k) (ratDiscRadius k)
      (ratDiscCenter c)
    exact ⟨F, hF, fun r hr => (hF' r hr).1⟩
  choose F hFm hFc using hex
  set Gs : Fin N → Rec2 N → ℕ → ℕ → ℂ → ℂ := fun j r k c => F j k c r with hGsdef
  have hGs : ∀ j r, CellMaps (K j r) (Gs j r) := fun j r k c hc ho => hFc j k c r ⟨hc, ho⟩
  refine ⟨Gs, hGs, ?_⟩
  rw [ae_all_iff]
  intro j
  rw [ae_all_iff]
  intro c
  by_cases hu : chartUsed ξ j c
  swap
  · exact ae_of_all _ fun _ _ _ h => absurd h hu
  by_cases hρ : (0 : ℝ) < c.radius
  swap
  · refine ae_of_all _ fun _ _ h _ => absurd h.1 fun h0 => hρ ?_
    exact_mod_cast h0
  set S : Set (Rec2 N) := (({r | live2 r j} ∩ toStop ⁻¹' recGood z ξ)
      ∩ {r | ∀ i, ξ j = .inl i → (toStop r j).isLeft}) ∩
    {r | c.ok (chartSide ξ j) (K j r) (Gs j r)} with hS
  have hSm : MeasurableSet S := by
    refine (((measurableSet_live2 j).inter (measurable_toStop (measurableSet_recGood z ξ))).inter ?_).inter
      (measurableSet_ok (hKcl j) (hKm j) (fun k d w hw => hFm j k d w hw) (hGs j) c)
    have e : {r : Rec2 N | ∀ i, ξ j = .inl i → (toStop r j).isLeft} =
        ⋂ i, ⋂ _ : ξ j = .inl i, (fun r : Rec2 N => toStop r j) ⁻¹' range Sum.inl := by
      ext r
      simp only [mem_ofPred_eq, mem_iInter, mem_preimage, mem_range, Sum.isLeft_iff]
      exact forall₂_congr fun _ _ => exists_congr fun _ => eq_comm
    rw [e]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (measurable_pi_apply j).comp measurable_toStop measurableSet_range_inl
  set f : Rec2 N → ℂ → ℂ := fun r => if r ∈ S then cutChart (Gs j r) c else id with hf
  have hfpos : ∀ r ∈ S, EqOn (f r) (c.map (Gs j r)) (halfDisk c.radius) := fun r hr w hw => by
    simp only [hf, ite_eq_left hr]; exact cutChart_eqOn _ _ hw
  have hfneg : ∀ r, r ∉ S → f r = id := fun r hr => ite_eq_right hr
  have hB : ∀ r ∈ S, bankChart (H \ K j r) c.radius (f r) ∧ MapsTo (f r) (halfDisk c.radius) H := by
    rintro r hr
    have hm := chart_mapsTo z ξ j hr.1.1.2 hr.1.2 (hGs j r) hr.2 hu
    have hb := bankChart_of_ok (U := univ) (K := K j r) (A := univ \ K j r)
      (hKcl j r) rfl (hGs j r) (j := c)
      ⟨hr.2.1, subset_univ _, hr.2.2.2⟩
    have he := hfpos r hr
    refine ⟨⟨hb.1, hb.2.1.congr he, hb.2.2.1.congr he.symm, hm.congr he.symm, fun x hx L hL hLc => ?_⟩,
      fun w hw => (hm.congr he.symm hw).1⟩
    filter_upwards [hb.2.2.2.2 x hx L (hL.trans (sdiff_subset_sdiff_left (subset_univ _))) hLc,
      self_mem_nhdsWithin] with w hw hwd
    rwa [he hwd]
  have hfd : ∀ r, DifferentiableOn ℂ (f r) (halfDisk c.radius) := fun r => by
    by_cases hr : r ∈ S
    · exact (hB r hr).1.2.1
    · rw [hfneg r hr]; exact differentiableOn_id
  have hfi : ∀ r, InjOn (f r) (halfDisk c.radius) := fun r => by
    by_cases hr : r ∈ S
    · exact (hB r hr).1.2.2.1
    · rw [hfneg r hr]; exact injOn_id _
  have hfm : ∀ r, MapsTo (f r) (halfDisk c.radius) H := fun r => by
    by_cases hr : r ∈ S
    · exact (hB r hr).2
    · rw [hfneg r hr]; exact fun w hw => hw.1
  have hfR : ∀ w ∈ halfDisk c.radius, Measurable fun r => f r w := fun w _ => by
    have e : (fun r => f r w) = fun r => if r ∈ S then cutChart (Gs j r) c w else w := by
      funext r; simp only [hf]; split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hSm (measurable_cutChart (Gs := Gs j) (fun k d v hv => hFm j k d v hv) c w) measurable_const
  have hdec := cubeDecay_chartNoise (G := G) (P := P) (h := h) (M := M) (A := V) (R := R)
    (W := rest2Of z ξ) (F := S) (f := f) (ρ := c.radius) hρ hGm hh hMm hmean hR hRG
    (rest2Of_open z ξ) hV (measurable_gc_rest2Of z ξ) hSm hfd hfi hfm hfR (fun r hr => by
      refine ⟨⟨H \ K j r, (isOpen_lt continuous_const Complex.continuous_im).sdiff (hKcl j r)⟩,
        ?_, (hB r hr).1⟩
      intro w hw
      have he : K j r = recSet z ξ j (toStop r) := ite_eq_left hr.1.1.2
      refine ⟨hw.1, fun h => hw.2 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hr.1.1.1, he ▸ h⟩⟩)⟩)
  have hm : Measurable fun ω => chartNoise S f c.radius hρ (R ω, h ω - M ω) :=
    (measurable_chartNoise hρ hSm hfd hfi hfm hfR).comp (hR.prodMk (N25_2.measurable_fld_iff.2 fun φ =>
      ((N25_2.measurable_eval φ).comp hh).sub ((N25_2.measurable_eval φ).comp hMm)))
  filter_upwards [ae_good_of_cubeDecay hm hdec, hgood, hline] with ω hω hg hl hlive hok _
  have hr : R ω ∈ S := ⟨⟨⟨hlive, hg⟩, hl j⟩, hok⟩
  have key := bank_noise (F := S) (f := f) hρ hr (g := h ω - M ω) rfl hω
  have e : f (R ω) = cutChart (Gs j (R ω)) c := ite_eq_left hr
  rw [e] at key
  exact key

/-! ## The record of a sample -/

theorem chained_const {ι : Type*} (c : ℂ) : Chained (fun _ : ι => c) := by
  intro a b
  obtain ⟨M, hM⟩ := exists_nat_ge ‖c‖
  refine ⟨M, fun n => ReflTransGen.single ⟨?_, hM⟩⟩
  rw [dist_self]
  positivity

/-- For almost every sample the sets read from the record are the closed traces (a boundary line with
the real line added). -/
theorem ae_rec2Set {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {k : ℝ}
    (hk : flowing k) {b : Steps} (hb : b.valid) {h : Ω → HField} {x φ : Fin p → ℝ}
    {z : Fin q → ℂ} {θ : Fin q → ℝ} {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞}
    {γ : Fin q → Ω → Ray}
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → EReal}
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω) :
    ∀ᵐ ω ∂P,
      let r : Rec2 N := rec2 η ζ z γ k θ ξ σ ρ ω
      toStop r ∈ recGood z ξ ∧
      (∀ j i, ξ j = .inl i →
        recSet z ξ j (toStop r) = seen2 η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ)) ∧
      (∀ j i, ξ j = .inr i → live2 r j → recSet z ξ j (toStop r) = seen2 η z γ k θ ξ σ ρ j ω) ∧
      rest2Of z ξ r = rest2 η z γ k θ ξ σ ρ ω := by
  have hall : ∀ᵐ ω ∂P, ∀ w : Fin N → Bool,
      let s : StopVals N := fun j => fullRec η ζ z γ k θ ξ σ (fun j ω => (ρ j ω).toReal) w j ω
      s ∈ recGood z ξ ∧
      (∀ j i, ξ j = .inl i → recSet z ξ j s
        = fullSeen η z γ k θ ξ σ (fun j ω => (ρ j ω).toReal) w j ω ∪ range ((↑) : ℝ → ℂ)) ∧
      (∀ j i, ξ j = .inr i → recSet z ξ j s
        = fullSeen η z γ k θ ξ σ (fun j ω => (ρ j ω).toReal) w j ω) ∧
      recRest z ξ s = fullRest η z γ k θ ξ σ (fun j ω => (ρ j ω).toReal) w ω :=
    ae_all_iff.2 fun w => ae_fullRecSet P hk hb hη hγ hσζ
  filter_upwards [hall] with ω hω r
  set w : Fin N → Bool := fun j => decide (ρ j ω = ⊤) with hw
  obtain ⟨hgood, hL, hR, -⟩ := hω w
  set s : StopVals N := fun j => fullRec η ζ z γ k θ ξ σ (fun j ω => (ρ j ω).toReal) w j ω with hs
  have hpts : ∀ (r r' : StopVals N) j, r j = r' j → recPts z ξ r j = recPts z ξ r' j := by
    intro r r' j e
    unfold recPts
    rw [e]
  -- a piece which is not empty has the record of version 1
  have hsame : ∀ j, live2 r j → toStop r j = s j ∧
      seen2 η z γ k θ ξ σ ρ j ω = fullSeen η z γ k θ ξ σ (fun j ω => (ρ j ω).toReal) w j ω := by
    intro j hj
    rcases hξ : ξ j with i | i
    · constructor
      · simp only [toStop, r, rec2, hs, fullRec, hξ, Sum.elim_inl]
      · simp only [seen2, fullSeen, hξ, Sum.elim_inl]
    · have hbot : ρ j ω ≠ ⊥ := hj (ρ j ω, _) (by simp only [r, rec2, hξ, Sum.elim_inr]; rfl)
      constructor
      · by_cases ht : ρ j ω = ⊤
        · simp [toStop, r, rec2, hs, hw, fullRec, hξ, ht]
        · simp [toStop, r, rec2, hs, hw, fullRec, hξ, ht, hbot]
      · by_cases ht : ρ j ω = ⊤
        · simp [seen2, fullSeen, hw, hξ, ht]
        · simp [seen2, fullSeen, hw, hξ, ht, hbot]
  -- an empty stop
  have hempty : ∀ j, ¬ live2 r j → (∃ i, ξ j = .inr i ∧ ρ j ω = ⊥) := by
    intro j hj
    rcases hξ : ξ j with i | i
    · refine absurd (fun e he => ?_) hj
      simp only [r, rec2, hξ, Sum.elim_inl] at he
      exact absurd he Sum.inl_ne_inr
    · refine ⟨i, rfl, by_contra fun hbot => hj fun e he => ?_⟩
      simp only [r, rec2, hξ, Sum.elim_inr, Sum.inr.injEq] at he
      rw [← he]
      exact hbot
  have hset : ∀ j, live2 r j → recSet z ξ j (toStop r) = recSet z ξ j s := fun j hj => by
    rw [recSet, recSet, hpts _ _ j (hsame j hj).1]
  have h2 : ∀ j i, ξ j = .inl i →
      recSet z ξ j (toStop r) = seen2 η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ) := by
    intro j i hj
    have hl : live2 r j := by_contra fun h => by
      obtain ⟨i', hi', -⟩ := hempty j h
      rw [hj] at hi'
      cases hi'
    rw [hset j hl, hL j i hj, (hsame j hl).2]
  have h3 : ∀ j i, ξ j = .inr i → live2 r j →
      recSet z ξ j (toStop r) = seen2 η z γ k θ ξ σ ρ j ω := fun j i hj hl => by
    rw [hset j hl, hR j i hj, (hsame j hl).2]
  refine ⟨fun j => ?_, h2, h3, ?_⟩
  · by_cases hl : live2 r j
    · rw [hpts _ _ j (hsame j hl).1]
      exact hgood j
    · obtain ⟨i, hi, hbot⟩ := hempty j hl
      have e : recPts z ξ (toStop r) j = fun _ => z i := by
        funext a
        rcases a with a | a <;> simp [recPts, toStop, r, rec2, hi, hbot, rayPts]
      rw [e]
      exact chained_const _
  · have key : ∀ y ∈ H, ∀ j, (live2 r j ∧ y ∈ recSet z ξ j (toStop r)) ↔
        y ∈ seen2 η z γ k θ ξ σ ρ j ω := by
      intro y hy j
      by_cases hl : live2 r j
      · rw [and_iff_right hl]
        rcases hj : ξ j with i | i
        · rw [h2 j i hj, mem_union, or_iff_left]
          rintro ⟨t, rfl⟩
          exact lt_irrefl (0 : ℝ) (show (0 : ℝ) < (t : ℂ).im from hy)
        · rw [h3 j i hj hl]
      · obtain ⟨i, hi, hbot⟩ := hempty j hl
        have e : seen2 η z γ k θ ξ σ ρ j ω = ∅ := by simp [seen2, hi, hbot]
        rw [e]
        exact iff_of_false (fun h => hl h.1) (notMem_empty _)
    ext y
    simp only [rest2Of, rest2, Set.mem_sdiff, Set.mem_iUnion, exists_prop]
    exact and_congr_right fun hy => not_congr (exists_congr fun j => key y hy j)

/-! ## The values -/

/-- **Values of the mean**, stops in `[-∞, ∞]`, for any sigma-algebra which holds the record. -/
theorem full2_values_core {Ω : Type} (G : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hGm : G ≤ mΩ)
    (k : ℝ) (hk : flowing k) (b : Steps) (hb : b.valid)
    (h : Ω → HField) (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes)
    (hlaw : HasLawOn P h b.law)
    (x φ : Fin p → ℝ) (z : Fin q → ℂ) (θ : Fin q → ℝ)
    (η : Fin p → Ω → ℝ≥0 → ℂ) (ζ : Fin p → Ω → ℝ≥0∞) (γ : Fin q → Ω → Ray)
    (hη : ∀ i, InteractingSLE.IsFlowLine k b.value b.changes (x i) (φ i) P h (η i) (ζ i))
    (hγ : ∀ i, RaySample (.proper hWin b.mean) (.flow k 0 0) P (z i) (θ i) h (γ i))
    (ξ : Fin N → Fin p ⊕ Fin q) (σ : Fin N → Ω → ℝ≥0∞) (ρ : Fin N → Ω → EReal)
    (hσ : ∀ j, AEMeasurable (σ j) P) (hρ : ∀ j, AEMeasurable (ρ j) P)
    (hσζ : ∀ j i, ξ j = .inl i → ∀ᵐ ω ∂P, σ j ω ≤ ζ i ω)
    (hG : readSigma P (rec2 η ζ z γ k θ ξ σ ρ) ≤ G)
    (M : Ω → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (rest2 η z γ k θ ξ σ ρ ω))
    (hmean : GreenGiven P G h M (rest2 η z γ k θ ξ σ ρ)) :
    ∀ᵐ ω ∂P,
      (∀ j i, ξ j = .inr i →
        let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
        ∀ u ∈ A.I, (u : EReal) < ρ j ω → BankedIn k (M ω) A (rest2 η z γ k θ ξ σ ρ ω) u) ∧
      (∀ j i, ξ j = .inl i →
        let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
        ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
          BankedIn k (M ω) B (rest2 η z γ k θ ξ σ ρ ω) u) ∧
      (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen2 η z γ k θ ξ σ ρ j ω) → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[rest2 η z γ k θ ξ σ ρ ω] (y : ℂ)) (𝓝 (b.value y))) := by
  have hrec : AEMeasurable (rec2 η ζ z γ k θ ξ σ ρ) P :=
    full2_aemeasurable P hk hb hh hlaw hη hγ hσ hρ
  -- measurable versions of the field, of the mean and of the record
  set h' : Ω → HField := hlaw.1.mk h with hh'
  set M' : Ω → HField := hmean.1.mk M with hM'
  set R : Ω → Rec2 N := hrec.mk (rec2 η ζ z γ k θ ξ σ ρ) with hR
  have hh'm : Measurable h' := hlaw.1.measurable_mk
  have hM'm : Measurable M' := hmean.1.measurable_mk
  have hRm : Measurable R := hrec.measurable_mk
  have hhh : h =ᵐ[P] h' := hlaw.1.ae_eq_mk
  have hMM : M =ᵐ[P] M' := hmean.1.ae_eq_mk
  have hRae : rec2 η ζ z γ k θ ξ σ ρ =ᵐ[P] R := hrec.ae_eq_mk
  have hmean' : GreenGiven P G h' M' (rest2 η z γ k θ ξ σ ρ) := by
    refine ⟨hM'm.aemeasurable, fun B hB => ?_, fun ψ => ?_⟩
    · obtain ⟨C, hC, hCB⟩ := hmean.2.1 B hB
      refine ⟨C, hC, ?_⟩
      filter_upwards [hCB, hMM] with ω h1 h2
      rw [← h1]
      show M' ω ∈ B ↔ M ω ∈ B
      rw [h2]
    · have e : (fun ω => cis (h' ω ψ)) =ᵐ[P] fun ω => cis (h ω ψ) := by
        filter_upwards [hhh] with ω h1
        rw [h1]
      refine (condExp_congr_ae e).trans ((hmean.2.2 ψ).trans ?_)
      filter_upwards [hMM] with ω h1
      rw [h1]
  have hRG : MeasurableSpace.comap R inferInstance ≤ G := by
    refine le_trans ?_ hG
    rintro _ ⟨B, hB, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨hRm hB,
      (rec2 η ζ z γ k θ ξ σ ρ) ⁻¹' B, ⟨B, hB, rfl⟩, ?_⟩
    filter_upwards [hRae] with ω h1
    show R ω ∈ B ↔ rec2 η ζ z γ k θ ξ σ ρ ω ∈ B
    rw [h1]
  -- the record read from the pieces
  have hrs := ae_rec2Set P hk hb hη hγ hσζ (z := z) (θ := θ) (ρ := ρ)
  have hgood : ∀ᵐ ω ∂P, toStop (R ω) ∈ recGood z ξ := by
    filter_upwards [hrs, hRae] with ω h1 h2
    exact h2 ▸ h1.1
  have hV : ∀ᵐ ω ∂P, rest2 η z γ k θ ξ σ ρ ω = rest2Of z ξ (R ω) := by
    filter_upwards [hrs, hRae] with ω h1 h2
    exact h2 ▸ h1.2.2.2.symm
  have hline : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → (toStop (R ω) j).isLeft := by
    filter_upwards [hRae] with ω h1 j i hij
    rw [← h1]
    simp [toStop, rec2, hij]
  obtain ⟨Gs, hGs, hzero⟩ := ae_noise_zero2 hGm hh'm hM'm hmean' z ξ hRm hRG hV hgood hline
  -- the closed sets
  have htr : ∀ ω j, IsClosed (seen2 η z γ k θ ξ σ ρ j ω) := fun ω j => by
    unfold seen2
    rcases ξ j with i | i
    · exact isClosed_closure
    · simp only [Sum.elim_inr]
      split_ifs
      · exact isClosed_closure
      · exact isClosed_empty
      · exact isClosed_closure
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  have hVo : ∀ ω, IsOpen (rest2 η z γ k θ ξ σ ρ ω) ∧ rest2 η z γ k θ ξ σ ρ ω ⊆ IGBlueprint.H :=
    fun ω => ⟨hHo.sdiff (isClosed_iUnion_of_finite (htr ω)), sdiff_subset⟩
  have hray : ∀ᵐ ω ∂P, ∀ i, ∀ r ∈ (Passage.ray hWin (z i) (γ i ω) k (θ i)).I,
      (Passage.ray hWin (z i) (γ i ω) k (θ i)).pos r ∈ IGBlueprint.H :=
    ae_all_iff.2 fun i => ray_sample_inside hk b hb (hγ i)
  have hlines : ∀ᵐ ω ∂P, ∀ i, ∀ s : ℝ≥0∞, s ≤ ζ i ω → ∀ r ∈ Ioo (0 : ℝ) 1,
      (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos r ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < s} →
      Banked k (h ω) (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))) r ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, |u - r| < δ →
        (boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))).pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ s} :=
    ae_all_iff.2 fun i => ae_line_clause hk hb hlaw (hη i)
  have hσ' : ∀ᵐ ω ∂P, ∀ j i, ξ j = .inl i → σ j ω ≤ ζ i ω := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun i => ?_
    by_cases hij : ξ j = .inl i
    · filter_upwards [hσζ j i hij] with ω h1 _ using h1
    · exact Eventually.of_forall fun _ h => absurd h hij
  have hfree := ae_real_free hGm hb hlaw hVo hharm hmean
  filter_upwards [hzero, hrs, hRae, hhh, hMM, hray, ae_ray_banked hk hb hlaw z θ γ hγ, hlines, hσ',
    hfree] with ω h0 h1 h2 h3 h4 h5 h6 h7 h8 h10
  set V := rest2 η z γ k θ ξ σ ρ ω with hVdef
  have hrg : toStop (R ω) ∈ recGood z ξ := h2 ▸ h1.1
  have hcut : ∀ j, recCut z ξ j (toStop (R ω))
      = recSet z ξ j (toStop (rec2 η ζ z γ k θ ξ σ ρ ω)) := fun j => by
    unfold recCut
    rw [ite_eq_left hrg, ← h2]
  have hzero' : ∀ j, live2 (R ω) j → ∀ cc : IGBlueprint.Lib.N30_2Fin.ChartIdx,
      cc.ok (chartSide ξ j) (recCut z ξ j (toStop (R ω))) (Gs j (R ω)) →
      InteractingSLE.ratDiscCenter cc.centre ∈ IGBlueprint.H →
      boundaryValue (pullAdd (hCap cc.radius) (IGBlueprint.Lib.N30_2Fin.cutChart (Gs j (R ω)) cc) (fun _ => 0) (h ω - M ω) : Fld (hCap cc.radius))
        (Ioo (-((cc.radius : ℝ) / 4)) ((cc.radius : ℝ) / 4)) 0 := fun j hl cc hcc hcH => by
    rw [h3, h4]
    exact h0 j cc hl hcc fun _ => hcH
  have hsub : ∀ j, V ⊆ IGBlueprint.H \ seen2 η z γ k θ ξ σ ρ j ω := fun j w hw =>
    ⟨hw.1, fun h => hw.2 (mem_iUnion_of_mem j h)⟩
  refine ⟨fun j i hij => ?_, fun j i hij => ?_, fun y hy hyb => ?_⟩
  · intro A r hr hrρ
    have hbot : ρ j ω ≠ ⊥ := fun h => by
      rw [h] at hrρ
      exact not_lt_bot hrρ
    have hl : live2 (rec2 η ζ z γ k θ ξ σ ρ ω) j := fun e he => by
      simp only [rec2, hij, Sum.elim_inr, Sum.inr.injEq] at he
      rw [← he]
      exact hbot
    have hK : recCut z ξ j (toStop (R ω)) = seen2 η z γ k θ ξ σ ρ j ω :=
      (hcut j).trans (h1.2.2.1 j i hij hl)
    have hO : chartSide ξ j = IGBlueprint.H := by
      unfold chartSide
      rw [ite_eq_right]
      rintro ⟨i', hi'⟩
      rw [hij] at hi'
      cases hi'
    have hst : ∀ t ∈ A.I, (ρ j ω ≠ ⊤ → t ≤ (ρ j ω).toReal) → A.pos t ∈ seen2 η z γ k θ ξ σ ρ j ω := by
      intro t ht htρ
      unfold seen2
      rw [hij]
      simp only [Sum.elim_inr]
      by_cases hw : ρ j ω = ⊤
      · rw [ite_eq_left hw]
        exact subset_closure ⟨t, ht, rfl⟩
      · rw [ite_eq_right hw, ite_eq_right hbot]
        exact subset_closure ⟨t, ⟨ht, htρ hw⟩, rfl⟩
    have hz := hzero' j (h2 ▸ hl)
    rw [hK, hO] at hz
    have hG' := hGs j (R ω)
    rw [hK] at hG'
    refine bankedIn_mean hHo (htr ω j) hG' hz (hsub j) (h5 i r hr) ?_
      fun σ' r' Φ L α ρ' hsc hm => h6 i r hr σ' r' Φ L α ρ' hsc (hm.mono_right fun w hw => (hw.1 : w ∈ IGBlueprint.H))
    intro σ' r' Φ L α ρ' hsc
    have h00 : (0 : ℝ) ∈ Ioo (-r') r' := ⟨neg_lt_zero.2 hsc.pos, hsc.pos⟩
    have hc : ContinuousAt ρ' 0 := hsc.time.continuousAt (Ioo_mem_nhds h00.1 h00.2)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r') r' ∧ (ρ j ω ≠ ⊤ → ρ' t < (ρ j ω).toReal) := by
      refine (Filter.eventually_mem_set.2 (Ioo_mem_nhds h00.1 h00.2)).and ?_
      by_cases hw : ρ j ω = ⊤
      · exact Eventually.of_forall fun t h => absurd hw h
      · have hlt : r < (ρ j ω).toReal := by
          have h := hrρ
          rw [← EReal.coe_toReal hw hbot] at h
          exact_mod_cast h
        exact (hc.eventually (Iio_mem_nhds (by rw [hsc.at_]; exact hlt))).mono fun t ht _ => ht
    obtain ⟨δ, hδ, hsubδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨ht1, ht2⟩ := hsubδ (y := t) (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ⟨ht.1, ht.2⟩)
    rw [(hsc.mem t ht1).2]
    exact hst (ρ' t) (hsc.mem t ht1).1 fun h => (ht2 h).le
  · intro B r hr hp
    have hl : live2 (rec2 η ζ z γ k θ ξ σ ρ ω) j := fun e he => by
      simp only [rec2, hij, Sum.elim_inl] at he
      exact absurd he Sum.inl_ne_inr
    have hcl := h7 i (σ j ω) (h8 j i hij) r hr hp
    have hK : recCut z ξ j (toStop (R ω)) = seen2 η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ) :=
      (hcut j).trans (h1.2.1 j i hij)
    have hO : chartSide ξ j = univ := by
      unfold chartSide
      rw [ite_eq_left ⟨i, hij⟩]
    have hst : seen2 η z γ k θ ξ σ ρ j ω = closure (η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) ≤ σ j ω}) := by
      unfold seen2
      rw [hij]
      rfl
    have hz := hzero' j (h2 ▸ hl)
    rw [hK, hO] at hz
    have hG' := hGs j (R ω)
    rw [hK] at hG'
    have hclosed : IsClosed (seen2 η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ)) :=
      (htr ω j).union Complex.isometry_ofReal.isClosedEmbedding.isClosed_range
    have hVK : V ⊆ IGBlueprint.H \ (seen2 η z γ k θ ξ σ ρ j ω ∪ range ((↑) : ℝ → ℂ)) := by
      intro w hw
      refine ⟨hw.1, fun h => ?_⟩
      rcases h with h | ⟨u, rfl⟩
      · exact (hsub j hw).2 h
      · have : (0 : ℝ) < (u : ℂ).im := hw.1
        simp at this
    refine bankedIn_mean isOpen_univ hclosed hG' hz hVK (mem_univ _) ?_
      fun σ' r' Φ L α ρ' hsc hm => hcl.1 σ' r' Φ L α ρ' hsc (hm.mono_right fun w hw => (hw.1 : w ∈ IGBlueprint.H))
    intro σ' r' Φ L α ρ' hsc
    obtain ⟨δ₀, hδ₀, hnear⟩ := hcl.2
    have h00 : (0 : ℝ) ∈ Ioo (-r') r' := ⟨neg_lt_zero.2 hsc.pos, hsc.pos⟩
    have hc : ContinuousAt ρ' 0 := hsc.time.continuousAt (Ioo_mem_nhds h00.1 h00.2)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Ioo (-r') r' ∧ |ρ' t - r| < δ₀ := by
      refine (Filter.eventually_mem_set.2 (Ioo_mem_nhds h00.1 h00.2)).and ?_
      have := Metric.tendsto_nhds.1 hc.tendsto δ₀ hδ₀
      simpa [Real.dist_eq, hsc.at_] using this
    obtain ⟨δ, hδ, hsubδ⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ, hδ, fun t ht => ?_⟩
    obtain ⟨ht1, ht2⟩ := hsubδ (y := t) (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 ⟨ht.1, ht.2⟩)
    rw [hst, (hsc.mem t ht1).2]
    exact Or.inl (subset_closure (hnear _ ht2))
  · have hcl : IsClosed (⋃ j, seen2 η z γ k θ ξ σ ρ j ω) := isClosed_iUnion_of_finite (htr ω)
    have hy' : (y : ℂ) ∈ (⋃ j, seen2 η z γ k θ ξ σ ρ j ω)ᶜ := fun h => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hy j hj
    obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl _ hy'
    exact h10 y hyb ⟨d, hd, fun w hw => ⟨hw.1, hball hw.2⟩⟩

/-- **Values of the mean**, the statement of the root. -/
theorem full2_values_holds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {k : ℝ} {b : Steps} {h : Ω → HField} {x φ : Fin p → ℝ} {z : Fin q → ℂ} {θ : Fin q → ℝ}
    {η : Fin p → Ω → ℝ≥0 → ℂ} {ζ : Fin p → Ω → ℝ≥0∞} {γ : Fin q → Ω → Ray}
    {ξ : Fin N → Fin p ⊕ Fin q} {σ : Fin N → Ω → ℝ≥0∞} {ρ : Fin N → Ω → EReal}
    (H₀ : Full2Hyp P k b h x φ z θ η ζ γ ξ σ ρ) (M : Ω → HField)
    (hharm : ∀ᵐ ω ∂P, HarmonicDist (M ω) (rest2 η z γ k θ ξ σ ρ ω))
    (hgreen : GreenGiven P (readSigma P (rec2 η ζ z γ k θ ξ σ ρ)) h M
      (rest2 η z γ k θ ξ σ ρ))
    (hF : ∀ χ : HTest, ∃ F : Rec2 N → ℝ, Measurable F ∧
      ∀ᵐ ω ∂P, M ω χ = F (rec2 η ζ z γ k θ ξ σ ρ ω)) :
    ∀ᵐ ω ∂P,
      (∀ j i, ξ j = .inr i →
        let A := Passage.ray hWin (z i) (γ i ω) k (θ i)
        ∀ u ∈ A.I, (u : EReal) < ρ j ω → BankedIn k (M ω) A (rest2 η z γ k θ ξ σ ρ ω) u) ∧
      (∀ j i, ξ j = .inl i →
        let B := boundaryPassage k (φ i) (completedTrace (η i ω) (ζ i ω))
        ∀ u ∈ B.I, B.pos u ∈ η i ω '' {t : ℝ≥0 | (t : ℝ≥0∞) < σ j ω} →
          BankedIn k (M ω) B (rest2 η z γ k θ ξ σ ρ ω) u) ∧
      (∀ y : ℝ, (∀ j, (y : ℂ) ∉ seen2 η z γ k θ ξ σ ρ j ω) → y ∉ b.changes →
        Tendsto (hvalue (M ω)) (𝓝[rest2 η z γ k θ ξ σ ρ ω] (y : ℂ)) (𝓝 (b.value y))) :=
  full2_values_core (readSigma P (rec2 η ζ z γ k θ ξ σ ρ)) P
    (MeasurableSpace.generateFrom_le fun _ hA => hA.1) k H₀.hk b H₀.hb h H₀.hh H₀.hlaw x φ z θ η ζ
    γ H₀.hη H₀.hγ ξ σ ρ (fun j => (H₀.hm j).1) (fun j => (H₀.hm j).2) H₀.hζ le_rfl M hharm hgreen

end IGBlueprint.PrintedIV
