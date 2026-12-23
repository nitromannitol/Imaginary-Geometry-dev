import IGBlueprint.Lib.N43_3FinMeaF

/-!
# Node 43.3: the outgoing word of a measurable slit

`Agree`: two slits which agree on the closed half-plane have one outgoing word. `exists_nice`: a random slit agrees almost
everywhere with one whose chart is jointly measurable. `aem_slitWord`: the outgoing word is almost everywhere measurable.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N43_3Fin

open IGBlueprint IGBlueprint.Lib

/-- The two slits agree on the closed half-plane. -/
structure Agree (l l' : ArmSlit) : Prop where
  o : l.opening = l'.opening
  s : l.seed = l'.seed
  t : l.other = l'.other
  f : EqOn l.f l'.f (closure half)

theorem maps_exchange : MapsTo exchange (closure half) (closure half) := by
  have h1 : MapsTo exchange half half := by
    rintro _ ⟨z, hz, rfl⟩
    have h0 : z ≠ 0 := fun h => by
      have h2 : 0 < z.im := hz
      rw [h] at h2; simp at h2
    refine ⟨-z⁻¹, N7_1F.J_mem hz, ?_⟩
    show pt (-z⁻¹) = dilation (-1) (invert (pt z))
    rw [show invert (pt z) = pt z⁻¹ from ite_eq_right h0]
    show pt (-z⁻¹) = pt (((-1 : ℝ) : ℂ) * z⁻¹)
    congr 1; push_cast; ring
  exact h1.closure N6_3.iso_exchange.continuous

theorem maps_invM (l : ArmSlit) : MapsTo l.invM (closure half) (closure half) := by
  intro p hp
  have h1 := maps_translate (-l.q) hp
  rw [Complex.ofReal_neg] at h1
  exact maps_translate l.opening (maps_exchange h1)

namespace Agree

variable {l l' : ArmSlit} (h : Agree l l')
include h

theorem q : l.q = l'.q := by unfold ArmSlit.q; rw [h.o]
theorem M (x : ℝ) : l.M x = l'.M x := by unfold ArmSlit.M; rw [h.q, h.o]
theorem invM : l.invM = l'.invM := by unfold ArmSlit.invM; rw [h.q, h.o]
theorem chart : EqOn l.chart l'.chart (closure half) := fun p hp => by
  show l.f (l.invM p) = l'.f (l'.invM p)
  rw [← h.invM]; exact h.f (maps_invM l hp)
theorem realAt (t : ℝ) : l.realAt t = l'.realAt t := by
  unfold ArmSlit.realAt; rw [h.chart (N13_1Fin.realPt_mem t)]

theorem steps (a : ArmInput) : l.steps a = l'.steps a := by
  have h1 : ∀ t, l.cum a t = l'.cum a t := fun t => by
    unfold ArmSlit.cum
    simp only [h.q, h.M, h.s, h.t, h.realAt]
  have h2 : l.switches a = l'.switches a := by
    unfold ArmSlit.switches
    have h3 : ∀ x r, l.f (realPt r) = realPt x ↔ l'.f (realPt r) = realPt x := fun x r => by
      rw [h.f (N13_1Fin.realPt_mem r)]
    simp only [h.q, h.M, h.s, h.t, h3]
  unfold ArmSlit.steps
  simp only [h1, h2]

theorem word (a : ArmInput) : l.word a = l'.word a := by
  unfold ArmSlit.word; rw [h.steps a]

end Agree

theorem steps_congr {a a' : ArmInput} (hK : a.K = a'.K) (hw : a.w = a'.w) (l : ArmSlit) : l.steps a = l.steps a' := by
  obtain ⟨K, w, z, h⟩ := a
  obtain ⟨K', w', z', h'⟩ := a'
  obtain rfl : K = K' := hK
  obtain rfl : w = w' := hw
  rfl

theorem word_congr {a a' : ArmInput} (hK : a.K = a'.K) (hw : a.w = a'.w) (l : ArmSlit) : l.word a = l.word a' := by
  have hk : a.k = a'.k := by show dual a.K = dual a'.K; rw [hK]
  unfold ArmSlit.word; rw [steps_congr hK hw l, hk]

section Mea

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} {a : Ω → ArmInput} {l : Ω → ArmSlit}
  {z₀ : ℂ}

/-- A slit whose chart and marks are jointly measurable. -/
structure Nice (L : Ω → ArmSlit) : Prop where
  o : Measurable fun ω => (L ω).opening
  s : Measurable fun ω => (L ω).seed
  t : Measurable fun ω => (L ω).other
  f : Measurable fun x : Ω × Sph => (L x.1).f x.2

theorem exists_nice (hz : ∀ ω, (a ω).z = z₀) (hc : AEMeasurable (fun ω => (a ω).first) P)
    (hA : ∀ᵐ ω ∂P, Arc (a ω) ∧ (l ω).valid (a ω)) :
    ∃ L : Ω → ArmSlit, Nice L ∧ ∀ᵐ ω ∂P, Agree (l ω) (L ω) := by
  obtain ⟨N, o, s, t, G, hN, -, ho, hs, ht, hG, hGm, he⟩ := exists_slit hz hc hA
  refine ⟨fun ω => ⟨fun p => if h : p ∈ closure half then G ω ⟨p, h⟩ else pole, 0, o ω, s ω, t ω⟩,
    ⟨ho, hs, ht, ?_⟩, ?_⟩
  · have hS : MeasurableSet {x : Ω × Sph | x.2 ∈ closure half} := isClosed_closure.measurableSet.preimage measurable_snd
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · have h1 : Measurable fun x : {x : Ω × Sph | x.2 ∈ closure half} => G x.1.1 ⟨x.1.2, x.2⟩ :=
        mea_joint hG hGm (measurable_fst.comp measurable_subtype_coe) (measurable_snd.comp measurable_subtype_coe) fun x => x.2
      refine (congrArg Measurable (funext fun x => ?_)).mpr h1
      exact dite_eq_left x.2
    · refine (congrArg Measurable (funext fun x => ?_)).mpr (measurable_const (a := pole))
      exact dite_eq_right x.2
  · filter_upwards [hN] with ω hω
    obtain ⟨-, h1, h2, h3, h4⟩ := he ω hω
    refine ⟨h1, h2, h3, fun p hp => ?_⟩
    show _ = dite _ _ _
    rw [dite_eq_left hp]; exact (h4 ⟨p, hp⟩).symm

/-- The preimage of a break under the chart is measurable. -/
theorem exists_pre {L : Ω → ArmSlit} (hL : Nice L) {N : Set Ω} (hN : MeasurableSet N) {y : ℝ}
    (hu : ∀ ω ∈ N, ∀ r r', (L ω).f (realPt r) = realPt y → (L ω).f (realPt r') = realPt y → r = r') :
    ∃ g : Ω → ℝ, Measurable g ∧ ∀ ω ∈ N, (Classical.epsilon fun r : ℝ => (r < 0 ∨ (L ω).other < r) ∧
      (L ω).f (realPt r) = realPt y) = g ω := by
  let S : Set (Ω × ℝ) := {x | x.1 ∈ N ∧ (x.2 < 0 ∨ (L x.1).other < x.2) ∧ (L x.1).f (realPt x.2) = realPt y}
  have hS : MeasurableSet S := by
    have g1 : Measurable fun x : Ω × ℝ => ((x.1, realPt x.2) : Ω × Sph) :=
      measurable_fst.prodMk (continuous_realPt.measurable.comp measurable_snd)
    have s1 : MeasurableSet {x : Ω × ℝ | x.1 ∈ N} := hN.preimage measurable_fst
    have s2 : MeasurableSet {x : Ω × ℝ | x.2 < 0} := measurableSet_lt measurable_snd measurable_const
    have s3 : MeasurableSet {x : Ω × ℝ | (L x.1).other < x.2} := measurableSet_lt (hL.t.comp measurable_fst) measurable_snd
    have s4 := measurableSet_eq_fun (hL.f.comp g1) (measurable_const (a := realPt y))
    exact s1.inter ((s2.union s3).inter s4)
  obtain ⟨g, hg, hgS⟩ := N7_3Fin.exists_of_graph hS fun ω r r' h h' => hu ω h.1 r r' h.2.2 h'.2.2
  have hD : MeasurableSet {ω | (ω, g ω) ∈ S} := hS.preimage (measurable_id.prodMk hg)
  refine ⟨fun ω => if (ω, g ω) ∈ S then g ω else Classical.epsilon fun _ : ℝ => False, Measurable.ite hD hg measurable_const,
    fun ω hω => ?_⟩
  by_cases h : (ω, g ω) ∈ S
  · refine Eq.trans ?_ (ite_eq_left h).symm
    have h1 := Classical.epsilon_spec (p := fun r : ℝ => (r < 0 ∨ (L ω).other < r) ∧ (L ω).f (realPt r) = realPt y)
      ⟨g ω, h.2⟩
    exact hgS ω _ ⟨hω, h1⟩
  · refine Eq.trans ?_ (ite_eq_right h).symm
    refine congrArg Classical.epsilon (funext fun r => ?_)
    refine propext ⟨fun h1 => ?_, False.elim⟩
    have h2 : (ω, r) ∈ S := ⟨hω, h1⟩
    have h3 := hgS ω r h2
    exact h (h3 ▸ h2)

/-- **The outgoing word of a random slit is measurable.** -/
theorem aem_slitWord (a₀ : ArmInput) (hK : ∀ ω, (a ω).K = a₀.K) (hw : ∀ ω, (a ω).w = a₀.w) (hz : ∀ ω, (a ω).z = z₀)
    (hc : AEMeasurable (fun ω => (a ω).first) P) (hA : ∀ᵐ ω ∂P, Arc (a ω) ∧ (l ω).valid (a ω))
    (hs : ∀ᵐ ω ∂P, ((l ω).steps (a ω)).valid) : AEMeasurable (fun ω => (l ω).word (a ω)) P := by
  obtain ⟨L, hL, hag⟩ := exists_nice hz hc hA
  obtain ⟨N, hN, hNm, hNs⟩ := ((hA.and hs).and hag).exists_measurable_mem
  have hpre : ∀ y : ℝ, ∃ g : Ω → ℝ, Measurable g ∧ (y ∈ a₀.w.breaks → ∀ ω ∈ N,
      (Classical.epsilon fun r : ℝ => (r < 0 ∨ (L ω).other < r) ∧ (L ω).f (realPt r) = realPt y) = g ω) := fun y => by
    by_cases hy : y ∈ a₀.w.breaks
    · obtain ⟨g, hg, h⟩ := exists_pre hL hNm (y := y) fun ω hω r r' e e' => by
        obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hNs ω hω
        rw [← h3.f (N13_1Fin.realPt_mem r)] at e
        rw [← h3.f (N13_1Fin.realPt_mem r')] at e'
        refine (marks_unique h1 h2).2.2.2 y (fun e => h1.off ?_) r r' e e'
        rw [← e, hw]; exact hy
      exact ⟨g, hg, fun _ => h⟩
    · exact ⟨0, measurable_const, fun h => absurd h hy⟩
  choose j hj hje using hpre
  let B : Ω → Steps := fun ω => if ω ∈ N then (L ω).steps a₀ else ⟨0, ∅⟩
  have hst : ∀ ω ∈ N, (l ω).steps (a ω) = (L ω).steps a₀ := fun ω hω =>
    (steps_congr (hK ω) (hw ω) _).trans ((hNs ω hω).2.steps a₀)
  have hBv : ∀ ω, (B ω).valid := fun ω => by
    by_cases h : ω ∈ N
    · show (ite _ _ _ : Steps).valid
      rw [ite_eq_left h, ← hst ω h]; exact (hNs ω h).1.2
    · show (ite _ _ _ : Steps).valid
      rw [ite_eq_right h]
      exact fun y _ => Eventually.of_forall fun _ => rfl
  have hBm : Measurable fun x : Ω × ℝ => (B x.1).value x.2 := by
    have e : (fun x : Ω × ℝ => (B x.1).value x.2) = fun x => if x.1 ∈ N then ((L x.1).steps a₀).value x.2 else 0 := by
      funext x
      show (ite _ _ _ : Steps).value x.2 = _
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite (hNm.preimage measurable_fst) (mea_slitValue hL.o hL.s hL.t hL.f a₀) measurable_const
  have hM : ∀ {u : Ω → ℝ}, Measurable u → Measurable fun ω => (L ω).M (u ω) := fun hu =>
    (mea_q hL.o).sub ((hu.sub hL.o).inv)
  let ys := (a₀.w.breaks.erase 0).toList
  let p : ℕ → Ω → ℝ := fun n ω => match n with
    | 0 => 0
    | 1 => (L ω).M (L ω).seed
    | 2 => (L ω).M (L ω).other
    | 3 => (L ω).q
    | n + 4 => (L ω).M (j (ys.getD n 0) ω)
  let q : ℕ → Ω → Prop := fun n ω => ω ∈ N ∧ n < ys.length + 4
  have hp : ∀ n, Measurable (p n) := fun n => by
    match n with
    | 0 => exact measurable_const
    | 1 => exact hM hL.s
    | 2 => exact hM hL.t
    | 3 => exact mea_q hL.o
    | n + 4 => exact hM (hj _)
  have h1 := mea_stepWord hBv hBm hp (q := q) (fun n => hNm.inter (MeasurableSet.const _)) (fun ω y => ?_) a₀.k
  · refine ⟨_, h1, ?_⟩
    filter_upwards [hN] with ω hω
    show (l ω).word (a ω) = (ite _ _ _ : Steps).word a₀.k 0 0
    rw [ite_eq_left hω, word_congr (hK ω) (hw ω), (hNs ω hω).2.word]
    rfl
  · by_cases hω : ω ∈ N
    · show y ∈ (ite _ _ _ : Steps).changes ↔ _
      rw [ite_eq_left hω]
      show y ∈ (L ω).switches a₀ ↔ _
      unfold ArmSlit.switches
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
      constructor
      · rintro ((h | h | h | h) | ⟨x, hx, rfl⟩)
        · exact ⟨0, ⟨hω, by omega⟩, h.symm⟩
        · exact ⟨1, ⟨hω, by omega⟩, h.symm⟩
        · exact ⟨2, ⟨hω, by omega⟩, h.symm⟩
        · exact ⟨3, ⟨hω, by omega⟩, h.symm⟩
        · obtain ⟨n, hn, e⟩ := List.getElem_of_mem (Finset.mem_toList.2 hx)
          refine ⟨n + 4, ⟨hω, by show n + 4 < ys.length + 4; have : n < ys.length := hn; omega⟩, ?_⟩
          show (L ω).M (j (ys.getD n 0) ω) = _
          rw [show ys.getD n 0 = x from by rw [List.getD_eq_getElem _ _ hn]; exact e,
            hje x (Finset.mem_of_mem_erase hx) ω hω]
      · rintro ⟨n, ⟨-, hn⟩, rfl⟩
        match n, hn with
        | 0, _ => exact Or.inl (Or.inl rfl)
        | 1, _ => exact Or.inl (Or.inr (Or.inl rfl))
        | 2, _ => exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
        | 3, _ => exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
        | n + 4, hn =>
          have hn' : n < ys.length := by omega
          have hx : ys.getD n 0 ∈ a₀.w.breaks.erase 0 := by
            rw [List.getD_eq_getElem _ _ hn']; exact Finset.mem_toList.1 (List.getElem_mem hn')
          refine Or.inr ⟨_, hx, ?_⟩
          show _ = (L ω).M (j (ys.getD n 0) ω)
          rw [← hje _ (Finset.mem_of_mem_erase hx) ω hω]
    · show y ∈ (ite _ _ _ : Steps).changes ↔ _
      rw [ite_eq_right hω]
      exact ⟨fun h => absurd h (Finset.notMem_empty y), fun ⟨_, h, _⟩ => absurd h.1 hω⟩

end Mea

end IGBlueprint.Lib.N43_3Fin
