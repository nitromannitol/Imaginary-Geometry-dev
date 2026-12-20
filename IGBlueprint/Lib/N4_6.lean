import IGBlueprint.Restart
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N4_7
import IGBlueprint.Lib.N25_2Markov
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_3Rep

/-! # Node 4.6: the opening graphs

The two opening clauses of node 4.6 (`atOpening` for the bare word and for `.one s 0 v`) come from
node 4.1 applied to the identity launch. The local field of that launch is the restriction
(`localField_id`), and its segment is the cut path (`segment_id`). Node 4.1 enters as the hypothesis
`Launch41 k` (its launch clause), so this file stays below `S04Local`.

* `ready_bare`, `ready_one`: the two words are ready (`-2 < v` for the second).
* **`exists_atOpening`**: an opening graph exists for every ready word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_6

open IGBlueprint IGBlueprint.Lib.N4_1

/-- The launch clause of node 4.1 at parameter `q`. -/
def Launch41 (q : ℝ) : Prop :=
  ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
    Equivalent (A.experiment N q) (B.experiment N q) ∧
    ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G

/-! ### The identity launch -/

/-- The ambient word in its own chart. -/
def idLaunch (w : Word) : Launch := ⟨w, id, fun _ => 0⟩

theorem argOf_zero_one : ArgOf 0 1 := by
  refine ⟨one_ne_zero, ?_⟩
  simp [IGBlueprint.cis]

theorem lift_id (U : Set ℂ) : Lift U (fun z => z) (fun _ => 0) :=
  ⟨continuousOn_const, fun z _ => by simp only [deriv_id'']; exact argOf_zero_one⟩

theorem idLaunch_valid {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready) :
    (idLaunch w).valid N := by
  have hsub : N.outer.inside ≤ hWin := inside_le_hWin hN.2.2.1
  refine ⟨hw, rfl, continuousOn_id, injOn_id _, ?_, ?_, ?_, lift_id _, ?_, fun x _ => rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hsub hz, rfl⟩
  · show pole ∉ id '' closure (onSphere N.outer.inside)
    rw [image_id]
    exact hN.2.2.1.2.2.2.2.2.2.2
  · exact differentiableOn_id
  · intro x _ y _ hxy
    exact hxy

theorem idLaunch_matches (N : Nest) (q : ℝ) (w : Word) :
    (idLaunch w).matchesOn N q (idLaunch w) :=
  fun _ _ => ⟨Iff.rfl, ⟨0, tendsto_const_nhds, tendsto_const_nhds⟩, fun _ => rfl⟩

/-- Pulling back by the identity, with no added function, is restriction. -/
theorem pullAdd_id {V : Window} (hV : V ≤ hWin) (g : ℂ → ℝ) (hg : ∀ z, g z = 0) (h : HField) :
    pullAdd V (fun z => z) g h = restrictField V h := by
  have hcoe : ∀ φ : Test V, ∀ z, asTest hWin φ z = φ z := fun φ => by
    have hex : ∃ ψ : Test hWin, ∀ z, ψ z = φ z :=
      ⟨TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := V) (Ω₂ := hWin) φ,
        fun z => by simp [TestFunction.monoCLM_apply, hV]⟩
    exact Classical.epsilon_spec hex
  have hint : ∀ φ : Test V, ∫ z, g z * φ z = 0 := fun φ => by simp [hg]
  have hP : PullAdd (fun z => z) g h (restrictField V h) := by
    intro φ
    refine ⟨asTest hWin φ, ?_, fun z _ => ?_, ?_⟩
    · rw [image_id']
      have : tsupport (asTest hWin φ : ℂ → ℝ) = tsupport (φ : ℂ → ℝ) := by
        congr 1
        funext z
        exact hcoe φ z
      rw [this]
      exact φ.tsupport_subset
    · simp only [deriv_id'', norm_one, one_pow, mul_one]
      exact hcoe φ z
    · rw [N4_7.restrictField_apply hV, hint, add_zero]
  have huniq : ∀ k : Fld V, PullAdd (fun z => z) g h k → k = restrictField V h := by
    intro k hk
    refine N25_2.fld_ext fun φ => ?_
    obtain ⟨ψ, hψs, hψ, hkφ⟩ := hk φ
    rw [image_id'] at hψs
    have hψe : ψ = asTest hWin φ := by
      ext z
      rw [hcoe]
      by_cases hz : z ∈ points V
      · have := hψ z hz
        simp only [deriv_id'', norm_one, one_pow, mul_one] at this
        exact this
      · rw [image_eq_zero_of_notMem_tsupport (fun h' => hz (hψs h')),
          image_eq_zero_of_notMem_tsupport (fun h' => hz (φ.tsupport_subset h'))]
    rw [hkφ, hint, add_zero, hψe, N4_7.restrictField_apply hV]
  exact huniq _ (Classical.epsilon_spec (p := PullAdd (fun z => z) g h) ⟨_, hP⟩)

theorem localField_id {N : Nest} (hN : N.valid) (q : ℝ) (w : Word) (h : HField) :
    (idLaunch w).localField N q h = restrictField N.middle.inside h := by
  show pullAdd N.middle.inside (fun z => z) (fun _ => -chi q * 0) h = _
  exact pullAdd_id (inside_le_hWin hN.2.1) _ (fun _ => by simp) h

theorem segment_id {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready) {c : Curve}
    (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (idLaunch w).segment N c = c.through N.inner.edge.trace := by
  show (c.through (id '' N.inner.edge.trace)).map
    (InverseOn id (closure (onSphere N.outer.inside))) = _
  have hsub := segment_trace_subset hN (idLaunch_valid hN hw) h0 hc
  simp only [idLaunch, image_id] at hsub
  rw [image_id]
  have htr : (c.through N.inner.edge.trace).trace ⊆ closure (onSphere N.outer.inside) :=
    hsub.trans (closure_inner_subset hN)
  have hEq : EqOn (InverseOn id (closure (onSphere N.outer.inside))) id
      (closure (onSphere N.outer.inside)) := fun y hy => by
    have hex : ∃ x, x ∈ closure (onSphere N.outer.inside) ∧ id x = y := ⟨y, hy, rfl⟩
    exact (Classical.epsilon_spec hex).2
  rw [N17_2Chart.map_congr htr hEq]
  exact N1_2.map_eq_self (N4_3Rep.hasRep _) fun _ _ => rfl

/-! ### The two words are ready -/

theorem sum_nil (p : Fin ([] : List (ℝ × ℝ)).length → Prop) {_ : DecidablePred p}
    (f : Fin ([] : List (ℝ × ℝ)).length → ℝ) : ∑ i ∈ Finset.univ.filter p, f i = 0 :=
  Finset.sum_eq_zero fun i _ => Fin.elim0 i

theorem sum_single (v : ℝ) (p : Fin [((0 : ℝ), v)].length → Prop) {_ : DecidablePred p}
    (f : Fin [((0 : ℝ), v)].length → ℝ) :
    ∑ i ∈ Finset.univ.filter p, f i = if p ⟨0, by simp⟩ then f ⟨0, by simp⟩ else 0 := by
  rw [Finset.sum_filter]
  have : (Finset.univ : Finset (Fin [((0 : ℝ), v)].length)) = {⟨0, by simp⟩} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by simpa using i.2)
  rw [this, Finset.sum_singleton]

theorem ready_bare : Word.bare.ready := by
  refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  rintro (h | h)
  · exact absurd ((sum_nil _ _).symm.trans_le h) (by norm_num)
  · exact absurd ((sum_nil _ _).symm.trans_le h) (by norm_num)

theorem ready_one (s : Side) {v : ℝ} (hv : -2 < v) : (Word.one s 0 v).ready := by
  cases s
  · have e : Word.one Side.left 0 v = ⟨[(0, v)], []⟩ := rfl
    rw [e]
    have hx : ∀ i, (⟨[(0, v)], []⟩ : Word).xL i = 0 := by
      intro i
      have : i = ⟨0, by simp⟩ := Fin.ext (by simpa using i.2)
      subst this; rfl
    refine ⟨⟨fun i j _ => by rw [hx, hx], fun i => (hx i).le, fun i => i.elim0,
      fun i => i.elim0⟩, ?_⟩
    rintro (h | h)
    · rw [sum_single] at h
      have h0 : (⟨[(0, v)], []⟩ : Word).xL ⟨0, by simp⟩ = 0 := rfl
      rw [if_pos h0] at h
      exact absurd h (not_le.2 hv)
    · exact absurd ((sum_nil _ _).symm.trans_le h) (by norm_num)
  · have e : Word.one Side.right 0 v = ⟨[], [(0, v)]⟩ := rfl
    rw [e]
    have hx : ∀ i, (⟨[], [(0, v)]⟩ : Word).xR i = 0 := by
      intro i
      have : i = ⟨0, by simp⟩ := Fin.ext (by simpa using i.2)
      subst this; rfl
    refine ⟨⟨fun i => i.elim0, fun i => i.elim0, fun i j _ => by rw [hx, hx],
      fun i => (hx i).ge⟩, ?_⟩
    rintro (h | h)
    · exact absurd ((sum_nil _ _).symm.trans_le h) (by norm_num)
    · rw [sum_single] at h
      have h0 : (⟨[], [(0, v)]⟩ : Word).xR ⟨0, by simp⟩ = 0 := rfl
      rw [if_pos h0] at h
      exact absurd h (not_le.2 hv)

/-! ### The opening graph -/

/-- **An opening graph exists** for every ready word (node 4.1 for the identity launch). -/
theorem exists_atOpening {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) {w : Word} (hw : w.ready)
    {N : Nest} (hN : N.valid) : ∃ G, atOpening N k w G := by
  obtain ⟨G, hGm, hA, -⟩ := (h41 N (idLaunch w) (idLaunch w) hN
    (idLaunch_valid hN hw) (idLaunch_valid hN hw) (idLaunch_matches N k w)).2
  refine ⟨G, hGm, ?_⟩
  filter_upwards [hA.1, ae_paired_geom hk hw.1] with x hx hg
  rw [← localField_id hN k w, hx]
  exact segment_id hN hw hg.1 hg.2

/-! ### Clause one from the opening graphs and the restart clauses -/

/-- The interior restart clause of `InteriorRecordGraph` for a given graph. -/
def RestartInt (N : Nest) (k : ℝ) (G : Fld N.middle.inside → Curve) : Prop :=
  ∀ (w : Word) (S : PrefixStop), w.ready → S.Valid →
    ∀ᵐ p ∂coupled k w, p.1.path ∈ S.hits → ∀ t : ℝ≥0,
      (t : ℝ≥0∞) < p.1.life → p.1.segment t = S.cut p.1.path → p.1.η t ∈ H →
      unobstructed N (p.1.reword w t) → localTest N k G p.1 p.2 t

/-- The boundary restart clause of `BoundaryRecordGraph` for a given graph. -/
def RestartBd (N : Nest) (k v : ℝ) (s : Side) (G : Fld N.middle.inside → Curve) : Prop :=
  ∀ w : Word, w.ready → ∀ᵐ p ∂coupled k w, ∀ t : ℝ≥0,
    p.1.landingEnd w s v t → unobstructed N (p.1.reword w t) →
      (p.1.reword w t).cum s 0 = v ∧ (p.1.reword w t).cum s.opp 0 = 0 ∧
      localTest N k G p.1 p.2 t

/-- **Clause one of node 4.6** from node 4.1 and the restart clauses for every opening graph. -/
theorem clause_one_of {k : ℝ} (hk : 0 < k) (h41 : Launch41 k) (s : Side) {v : ℝ} (hv : -2 < v)
    (hInt : ∀ N : Nest, N.valid → ∀ G, atOpening N k .bare G → RestartInt N k G)
    (hBd : ∀ N : Nest, N.valid → ∀ G, atOpening N k (.one s 0 v) G → RestartBd N k v s G) :
    ∀ N : Nest, N.valid → InteriorRecordGraph N k ∧ BoundaryRecordGraph N k v s := by
  intro N hN
  obtain ⟨G₁, hG₁⟩ := exists_atOpening hk h41 ready_bare hN
  obtain ⟨G₂, hG₂⟩ := exists_atOpening hk h41 (ready_one s hv) hN
  exact ⟨⟨G₁, hG₁, hInt N hN G₁ hG₁⟩, ⟨G₂, hG₂, hBd N hN G₂ hG₂⟩⟩

end IGBlueprint.Lib.N4_6
