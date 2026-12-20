import IGBlueprint.Lib.N37_3Cap

/-!
# Node 37.3: gluing consistent stages

For stages `b j` and times `τ j` (monotone) such that `b m` agrees with `b j` up to `τ j` for
`j ≤ m`, the glued stage `glueSt b τ` reads `b j` before `τ j` and lives up to `⨆ j, τ j`.

* `glueSt_apply`: before `τ j` the glued stage is `b j` (trace, driver and marks). Past its lifetime
  the glued driver and trace take the value `bump`, which makes them discontinuous there.
* `stopped_glue`: stopped strictly before `τ j`, the glued stage is the stopped `b j`.
* `trace_glue`: if every `b j` has the trace clause with `τ j` below its lifetime, some `τ j` is
  positive and every cap with flat in `I` is crossed by some `b j` before `τ j`, the glued stage
  has the trace clause.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N37_3Ed

open IGBlueprint IGBlueprint.RootData

/-- The first index whose time exceeds `t`. -/
def idx (τ : ℕ → ℝ≥0) (t : ℝ≥0) : ℕ := if h : ∃ j, t < τ j then Nat.find h else 0

/-- One more than the supremum of the norms of `f` at the rational times before `L`. -/
def bump {E : Type*} [SeminormedAddCommGroup E] (f : ℝ≥0 → E) (L : ℝ≥0∞) : ℝ :=
  (⨆ q : ℚ, if ((N37_3.gq q : ℝ≥0) : ℝ≥0∞) < L then ENNReal.ofReal ‖f (N37_3.gq q)‖
    else 0).toReal + 1

/-- The glued stage. Past its lifetime its driver and trace jump above their earlier values. -/
def glueSt (b : ℕ → Stage) (τ : ℕ → ℝ≥0) : Stage :=
  ⟨⟨fun t => if (t : ℝ≥0∞) < ⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞) then (b (idx τ t)).W t
      else bump (fun s => (b (idx τ s)).W s) (⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞)),
    fun e i t => (b (idx τ t)).V e i t, ⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞)⟩,
    fun t => if (t : ℝ≥0∞) < ⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞) then (b (idx τ t)).η t
      else ((bump (fun s => (b (idx τ s)).η s) (⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞)) : ℝ) : ℂ)⟩

/-- Consistency of the stages up to the times. -/
def Consistent (b : ℕ → Stage) (τ : ℕ → ℝ≥0) : Prop :=
  ∀ j m, j ≤ m → ∀ t ≤ τ j, (b m).η t = (b j).η t ∧ (b m).W t = (b j).W t ∧
    ∀ e i, (b m).V e i t = (b j).V e i t

theorem idx_spec {τ : ℕ → ℝ≥0} {t : ℝ≥0} {j : ℕ} (ht : t < τ j) :
    t < τ (idx τ t) ∧ idx τ t ≤ j := by
  have hex : ∃ j, t < τ j := ⟨j, ht⟩
  rw [idx, dif_pos hex]
  exact ⟨Nat.find_spec hex, Nat.find_min' hex ht⟩

theorem glueSt_apply {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hb : Consistent b τ) {t : ℝ≥0} {j : ℕ}
    (ht : t < τ j) : (glueSt b τ).η t = (b j).η t ∧ (glueSt b τ).W t = (b j).W t ∧
      ∀ e i, (glueSt b τ).V e i t = (b j).V e i t := by
  obtain ⟨h1, h2⟩ := idx_spec ht
  obtain ⟨e1, e2, e3⟩ := hb _ _ h2 t h1.le
  have hL : (t : ℝ≥0∞) < ⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞) :=
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ht) (le_iSup (fun j => ((τ j : ℝ≥0) : ℝ≥0∞)) j)
  refine ⟨?_, ?_, fun e i => (e3 e i).symm⟩
  · show (if (t : ℝ≥0∞) < ⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞) then (b (idx τ t)).η t else _) = _
    rw [if_pos hL]; exact e1.symm
  · show (if (t : ℝ≥0∞) < ⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞) then (b (idx τ t)).W t else _) = _
    rw [if_pos hL]; exact e2.symm

theorem glue_life (b : ℕ → Stage) (τ : ℕ → ℝ≥0) :
    (glueSt b τ).life = ⨆ j, ((τ j : ℝ≥0) : ℝ≥0∞) := rfl

theorem exists_lt_of_lt_life {b : ℕ → Stage} {τ : ℕ → ℝ≥0} {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < (glueSt b τ).life) : ∃ j, t < τ j := by
  obtain ⟨j, hj⟩ := lt_iSup_iff.1 ht
  exact ⟨j, ENNReal.coe_lt_coe.1 hj⟩

theorem stage_extGl {a c : Stage} (hW : a.W = c.W) (hV : a.V = c.V) (hl : a.life = c.life)
    (hη : a.η = c.η) : a = c := by
  cases a with
  | mk ad aη =>
    cases c with
    | mk cd cη =>
      cases ad
      cases cd
      simp only at hW hV hl hη
      subst hW hV hl hη
      rfl

theorem stopped_glue {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hb : Consistent b τ) {t : ℝ≥0} {j : ℕ}
    (ht : t < τ j) : stopped (glueSt b τ) t = stopped (b j) t := by
  have key : ∀ u : ℝ≥0, min t u < τ j := fun u => lt_of_le_of_lt (min_le_left _ _) ht
  refine stage_extGl ?_ ?_ rfl ?_
  · funext u
    exact (glueSt_apply hb (key u)).2.1
  · funext e i u
    exact (glueSt_apply hb (key u)).2.2 e i
  · funext u
    exact (glueSt_apply hb (key u)).1

/-- **The glued stage has the trace clause.** -/
theorem trace_glue {d : RootData} {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hb : Consistent b τ)
    (htr : ∀ j, d.trace (b j)) (hτL : ∀ j, ((τ j : ℝ≥0) : ℝ≥0∞) < (b j).life)
    (hpos : ∃ j, 0 < τ j)
    (hcross : ∀ B : Cap, B.valid → B.flat ⊆ d.I →
      ∃ j, ∃ t < τ j, pt ((b j).η t) ∈ B.edge.trace) :
    d.trace (glueSt b τ) := by
  obtain ⟨j₀, hj₀⟩ := hpos
  have hlt : ∀ {t : ℝ≥0} {j : ℕ}, t < τ j → (t : ℝ≥0∞) < (glueSt b τ).life := fun {t j} h =>
    lt_of_lt_of_le (ENNReal.coe_lt_coe.2 h) (le_iSup (fun j => ((τ j : ℝ≥0) : ℝ≥0∞)) j)
  have hbl : ∀ {t : ℝ≥0} {j : ℕ}, t < τ j → (t : ℝ≥0∞) < (b j).life := fun {t j} h =>
    lt_trans (ENNReal.coe_lt_coe.2 h) (hτL j)
  refine ⟨lt_of_le_of_lt bot_le (hlt hj₀), ?_, ?_, ?_, ?_, ?_⟩
  · rw [(glueSt_apply hb hj₀).1]; exact (htr j₀).2.1
  · rw [(glueSt_apply hb hj₀).2.1]; exact (htr j₀).2.2.1
  · intro t ht
    obtain ⟨j, hj⟩ := exists_lt_of_lt_life ht
    obtain ⟨hL, hR⟩ := (htr j).2.2.2.1 t (hbl hj)
    have hs : (glueSt b τ).toDrive.stopW t = (b j).toDrive.stopW t := funext fun u =>
      (glueSt_apply hb (lt_of_le_of_lt (min_le_left t u) hj)).2.1
    have hV : ∀ e i u, u ∈ Icc 0 t → (glueSt b τ).V e i u = (b j).V e i u := fun e i u hu =>
      (glueSt_apply hb (lt_of_le_of_lt hu.2 hj)).2.2 e i
    refine ⟨fun i => ?_, fun i => ?_⟩
    · obtain ⟨v, hv, hev⟩ := hL i
      refine ⟨v, by rw [hs]; exact hv, fun u hu => ?_⟩
      show (glueSt b τ).V .left i u = v u
      rw [hV _ _ u hu]
      exact hev hu
    · obtain ⟨v, hv, hev⟩ := hR i
      refine ⟨v, by rw [hs]; exact hv, fun u hu => ?_⟩
      show (glueSt b τ).V .right i u = v u
      rw [hV _ _ u hu]
      exact hev hu
  · intro t ht
    obtain ⟨j, hj⟩ := exists_lt_of_lt_life ht
    rw [stopped_glue hb hj, (glueSt_apply hb hj).1]
    exact (htr j).2.2.2.2.1 t (hbl hj)
  · intro B hB hBI
    obtain ⟨j, t, ht, hmem⟩ := hcross B hB hBI
    exact ⟨t, hlt ht, by rw [(glueSt_apply hb ht).1]; exact hmem⟩

/-- **The edge of the glued stage** at a cap whose edge `b j` reaches before `τ j`. -/
theorem edge_glue {d : RootData} {b : ℕ → Stage} {τ : ℕ → ℝ≥0} (hb : Consistent b τ) {j : ℕ}
    (hcj : Continuous (b j).η) {B : Cap} {t : ℝ≥0} (ht : t < τ j)
    (hmem : pt ((b j).η t) ∈ B.edge.trace) : d.edge (glueSt b τ) B = d.edge (b j) B := by
  have hT : IsClosed B.edge.trace := (N37_3.isCompact_trace _).isClosed
  set Sj := {s : ℝ≥0 | pt ((b j).η s) ∈ B.edge.trace} with hSj
  set Sg := {s : ℝ≥0 | pt ((glueSt b τ).η s) ∈ B.edge.trace} with hSg
  have hSc : IsClosed Sj := hT.preimage ((OnePoint.continuous_coe (X := ℂ)).comp hcj)
  have hsS : sInf Sj ∈ Sj := hSc.csInf_mem ⟨t, hmem⟩ (OrderBot.bddBelow Sj)
  have hst : sInf Sj < τ j := lt_of_le_of_lt (csInf_le (OrderBot.bddBelow Sj) hmem) ht
  have hiff : ∀ s < τ j, s ∈ Sg ↔ s ∈ Sj := fun s hs => by
    show pt ((glueSt b τ).η s) ∈ B.edge.trace ↔ pt ((b j).η s) ∈ B.edge.trace
    rw [(glueSt_apply hb hs).1]
  have hgS : sInf Sj ∈ Sg := (hiff _ hst).2 hsS
  have heq : sInf Sg = sInf Sj := by
    refine le_antisymm (csInf_le (OrderBot.bddBelow Sg) hgS) (le_csInf ⟨_, hgS⟩ fun s hs => ?_)
    by_contra hlt
    push Not at hlt
    exact notMem_of_lt_csInf hlt (OrderBot.bddBelow Sj) ((hiff s (hlt.trans hst)).1 hs)
  have hex : exit (glueSt b τ) B = exit (b j) B := heq
  show (glueSt b τ).segment (exit (glueSt b τ) B) = (b j).segment (exit (b j) B)
  rw [hex]
  unfold Stage.segment
  refine N1_2.ofFun_congr fun u hu => ?_
  have hle : ((exit (b j) B : ℝ) * u).toNNReal ≤ exit (b j) B := by
    rw [Real.toNNReal_le_iff_le_coe]
    exact mul_le_of_le_one_right (exit (b j) B).2 hu.2
  rw [(glueSt_apply hb (lt_of_le_of_lt hle hst)).1]

/-- **The cap graphs of a nested family of cut-offs are consistent** almost surely. -/
theorem ae_consistent {d : RootData} {v : ℂ → ℝ} (hd : d.valid v) {G : HField → Stage}
    (hc : ∀ g, N37_3Kl.AllCont (G g))
    (htr : ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k), d.trace (G h))
    (hloc : ∀ N : Nest, N.valid → N.outer.flat ⊆ d.I → ∃ f, atOpening N d.k d.word f ∧
      ∀ᵐ h ∂gffLaw hWin (d.word.mean d.k),
        d.edge (G h) N.inner = f (restrictField N.middle.inside h))
    {w : ℕ → ℂ → ℝ} (hw : ∀ j, Cutoff (w j)) {N : ℕ → Nest} (hN : ∀ j, (N j).valid)
    (hNI : ∀ j, (N j).outer.flat ⊆ d.I)
    (heq : ∀ j m, j ≤ m → ∀ z ∈ points (N j).middle.inside, w j z = w m z) :
    ∀ᵐ h ∂gffLaw hWin v,
      Consistent (fun j => G (capShift d v (w j) h))
        (fun j => exit (G (capShift d v (w j) h)) (N j).inner) ∧
      (∀ j, d.trace (G (capShift d v (w j) h))) ∧
      ∀ j, ((exit (G (capShift d v (w j) h)) (N j).inner : ℝ≥0) : ℝ≥0∞) <
        (G (capShift d v (w j) h)).life := by
  have hpair : ∀ j m, ∀ᵐ h ∂gffLaw hWin v, j ≤ m →
      d.trace (G (capShift d v (w j) h)) ∧ d.trace (G (capShift d v (w m) h)) ∧
      exit (G (capShift d v (w j) h)) (N j).inner = exit (G (capShift d v (w m) h)) (N j).inner ∧
      ((exit (G (capShift d v (w j) h)) (N j).inner : ℝ≥0) : ℝ≥0∞) <
        (G (capShift d v (w j) h)).life ∧
      ((exit (G (capShift d v (w j) h)) (N j).inner : ℝ≥0) : ℝ≥0∞) <
        (G (capShift d v (w m) h)).life ∧
      ∀ t ≤ exit (G (capShift d v (w j) h)) (N j).inner,
        (G (capShift d v (w j) h)).η t = (G (capShift d v (w m) h)).η t ∧
        (G (capShift d v (w j) h)).W t = (G (capShift d v (w m) h)).W t ∧
        ∀ e i, (G (capShift d v (w j) h)).V e i t = (G (capShift d v (w m) h)).V e i t := by
    intro j m
    by_cases hjm : j ≤ m
    · filter_upwards [cap_agree hd hc htr hloc (hw j) (hw m) (hN j) (hNI j) (heq j m hjm)]
        with h hh _ using hh
    · exact Eventually.of_forall fun _ h => absurd h hjm
  have hall := ae_all_iff.2 fun j => ae_all_iff.2 fun m => hpair j m
  filter_upwards [hall] with h hh
  refine ⟨fun j m hjm t ht => ?_, fun j => (hh j j le_rfl).1, fun j => (hh j j le_rfl).2.2.2.1⟩
  obtain ⟨-, -, -, -, -, hag⟩ := hh j m hjm
  obtain ⟨e1, e2, e3⟩ := hag t ht
  exact ⟨e1.symm, e2.symm, fun e i => (e3 e i).symm⟩

end IGBlueprint.Lib.N37_3Ed
