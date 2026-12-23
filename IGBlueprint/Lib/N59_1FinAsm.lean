import IGBlueprint.Lib.Stm59_1
import IGBlueprint.Lib.N59_1FinTop

/-!
# Node 59.1: the assembly, second part

`ahead`: two walks which arrive together at a point go on together. `same_tail`: the statement of 59.1 for one sample.
`assembly`: 59.1 from the four steps of `N59_1FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_1Fin

open IGBlueprint.Lib.N62_8Fin (Sample Carrier)

variable {A B : Curve} {a b t v r r' : ℝ} {C : Set Sample} {k θ : ℝ} {bd : Steps} {g : HField} {S S' : Curve}

theorem near_absurd {σ : Side} {y : ℝ} {P Q : ℝ → Prop} (h : ∀ v, P v → ¬ Q v) (hP : Near bd k θ σ y P) (hQ : Near bd k θ σ y Q) :
    False := by
  have : (𝓝[{x | 0 < σ.sign * (x - y)}] y).NeBot := by
    cases σ
    · have : {x : ℝ | 0 < Side.left.sign * (x - y)} = Iio y := by
        ext x; simp only [Side.sign, neg_one_mul, mem_ofPred_eq, mem_Iio]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
    · have : {x : ℝ | 0 < Side.right.sign * (x - y)} = Ioi y := by
        ext x; simp only [Side.sign, one_mul, mem_ofPred_eq, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [this]; infer_instance
  obtain ⟨x, h1, h2⟩ := (hP.and hQ).exists
  exact h _ h1 h2

/-- **Two walks which arrive together go on together.** -/
theorem ahead (hTurn : TurnStep k) (hA : Track C k θ bd g r S A) (hB : Track C k θ bd g r' S' B)
    (hFlow : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, A.run t ∉ S.trace → B.run v ∉ S'.trace → Meet A B t v → ∀ y : ℝ,
      A.run t = realPt y → ∀ σ : Side, 0 < σ.sign * (y - r) → 0 < σ.sign * (y - r') → ∀ q ∈ Ioc t 1, ∀ p ∈ Ioc v 1,
        (∀ a < t, ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ bd.changes) ∧
          Restart C k bd g r S A σ u x q ∧ Restart C k bd g r' S' B σ e x p) → Ahead A B t v)
    (hInner : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, Meet A B t v → A.run t ∈ half → Ahead A B t v)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (h : Meet A B t v) : Ahead A B t v := by
  have hmem : A.run t ∈ closure half := hA.sub (mem_image_of_mem _ ⟨ht.1.le, ht.2.le⟩)
  rcases N7_3Fin.closed_cases hmem with h1 | h1 | ⟨y, hy⟩
  · exact hInner t ht v hv h h1
  · have h2 : A.run t = A.run 1 := h1.trans hA.finish.symm
    exact absurd (hA.simple ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ h2) ht.2.ne
  have hy' : B.run v = realPt y := h.run ▸ hy
  obtain ⟨σ, hσ⟩ := side_or (y := y) (r := r) fun e => hA.root t ht (e ▸ hy)
  have hσ' := side_eq hTurn hA hB ht hv h hy hσ
  rcases hA.go t ht y hy σ hσ with ⟨l1, y₁, hy₁, l2⟩ | ⟨l1, q, hq, l2, l3⟩ <;>
    rcases hB.go v hv y hy' σ hσ' with ⟨m1, y₂, hy₂, m2⟩ | ⟨m1, p, hp, m2, m3⟩
  · -- both go on along the line
    have key : ∃ x : ℝ, 0 < σ.sign * (x - y) ∧ 0 ≤ σ.sign * (y₁ - x) ∧ 0 ≤ σ.sign * (y₂ - x) := by
      rcases le_total (σ.sign * (y₁ - y)) (σ.sign * (y₂ - y)) with h1 | h1
      · exact ⟨y₁, hy₁, by simp, by nlinarith⟩
      · exact ⟨y₂, hy₂, by nlinarith, by simp⟩
    obtain ⟨x, h1, h2, h3⟩ := key
    obtain ⟨q, hq, e1⟩ := l2 x h1 h2
    obtain ⟨p, hp, e2⟩ := m2 x h1 h3
    exact ⟨q, hq, p, hp, e1.trans e2.symm⟩
  · exact absurd (near_absurd (fun v (h1 : v ≤ -2) (h2 : -2 < v) => absurd h1 (not_le.2 h2)) l1 m1) id
  · exact absurd (near_absurd (fun v (h1 : v ≤ -2) (h2 : -2 < v) => absurd h1 (not_le.2 h2)) m1 l1) id
  -- both go on as flow lines
  refine hFlow t ht v hv (hA.off t ht) (hB.off v hv) h y hy σ hσ hσ' q hq p hp fun a ha => ?_
  have same : ∀ {P : Prop}, (LandsAt A t ∨ LineAt A r t y) → (LandsAt B v ∨ LineAt B r' v y) →
      ∃ u ∈ Ioc a t, ∃ e ∈ Ioc (0 : ℝ) v, ∃ x : ℝ, A.part u t = B.part e v ∧ (u = t ∧ e = v ∨ y ∉ bd.changes) ∧
          Restart C k bd g r S A σ u x q ∧ Restart C k bd g r' S' B σ e x p := fun h1 h2 =>
    ⟨t, ⟨ha, le_rfl⟩, v, ⟨hv.1, le_rfl⟩, y, arc_point h.run, Or.inl ⟨rfl, rfl⟩, l2 h1, m2 h2⟩
  rcases hA.arr t ht y hy with hl | hl | hl
  · exact same (P := True) (Or.inl hl) (Or.inl (lands_of_meet hA.simple hB.simple ht.2.le hv.2.le h hl))
  · refine same (P := True) (Or.inr hl) ?_
    rcases hB.arr v hv y hy' with hl' | hl' | hl'
    · exact Or.inl hl'
    · exact Or.inr hl'
    · exact absurd (acc_symm hB.simple hA.simple hv.2.le ht.2.le h.symm hl') (line_not_acc hA.simple ht.2.le hl)
  · obtain ⟨h1, a₁, ha₁, h2⟩ := l3 hl
    obtain ⟨-, b₁, hb₁, h4⟩ := m3 (acc_symm hA.simple hB.simple ht.2.le hv.2.le h hl)
    obtain ⟨u, hu, e, he, hu0, he0, h5, hm, hlu, hle, x, hx⟩ := acc_of_meet hA.simple hB.simple ht.2.le hv.2.le h hl (max a a₁)
      (max_lt ha ha₁) b₁ hb₁
    exact ⟨u, ⟨(le_max_left _ _).trans_lt hu.1, hu.2.le⟩, e, ⟨he0, he.2.le⟩, x, h5, Or.inr h1,
      h2 u ⟨(le_max_right _ _).trans_lt hu.1, hu.2⟩ hlu x hx, h4 e he hle x (hm.run ▸ hx)⟩

/-- **The tails of two walks are the same.** -/
theorem tail_eq (hA : Track C k θ bd g r S A) (hB : Track C k θ bd g r' S' B)
    (hAhead : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, Meet A B t v → Ahead A B t v)
    (ht : t ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) (h : Meet A B t v) : A.part t 1 = B.part v 1 ∧ (A.run t = pole → t = 1 ∧ v = 1) := by
  have h01 : (1 : ℝ) ∈ unitInterval := ⟨zero_le_one, le_rfl⟩
  have eA : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → A.run t = pole → t = 1 := fun ht h1 =>
    hA.simple ⟨ht.1.le, ht.2⟩ h01 (h1.trans hA.finish.symm)
  have eB : ∀ {t : ℝ}, t ∈ Ioc (0 : ℝ) 1 → B.run t = pole → t = 1 := fun ht h1 =>
    hB.simple ⟨ht.1.le, ht.2⟩ h01 (h1.trans hB.finish.symm)
  refine ⟨?_, fun h1 => ⟨eA ht h1, eB hv (h.run ▸ h1)⟩⟩
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨p, hp, q, hq, h1, h2⟩ := arc_all hA.simple hB.simple ha.1 ha.2 ht.2 hb.1 hb.2 hv.2 h fun p hp q hq h1 => by
    have hp' : a < p := ha.2.trans_le hp.1
    have hq' : b < q := hb.2.trans_le hq.1
    obtain ⟨p', hp1, q', hq1, h2⟩ := hAhead p ⟨ha.1.trans_lt hp', hp.2⟩ q ⟨hb.1.trans_lt hq', hq.2⟩
      ⟨a, ⟨ha.1, hp'⟩, b, ⟨hb.1, hq'⟩, h1⟩
    exact ⟨p', hp1, q', hq1, arc_glue hA.simple hB.simple ha.1 hp' hp1.1.le hp1.2 hb.1 hq' hq1.1.le hq1.2 h1 h2⟩
  have hap : a < p := ha.2.trans_le hp.1
  have hbq : b < q := hb.2.trans_le hq.1
  have hr := (arc_run h1).2
  have hpq : p = 1 ∧ q = 1 := by
    rcases h2 with e | e
    · refine ⟨e, eB ⟨hb.1.trans_lt hbq, hq.2⟩ ?_⟩
      rw [← hr, e]; exact hA.finish
    · refine ⟨eA ⟨ha.1.trans_lt hap, hp.2⟩ ?_, e⟩
      rw [hr, e]; exact hB.finish
  rw [hpq.1, hpq.2] at h1
  have hrun := (arc_run h).2
  rcases hv.2.eq_or_lt with e | hv1
  · have h3 : t = 1 := eA ht (by rw [hrun, e]; exact hB.finish)
    rw [h3, e]
    exact arc_point (hA.finish.trans hB.finish.symm)
  · obtain ⟨c, hc, h3, h4, -⟩ := arc_cut hA.simple hB.simple ha.1 (hap.trans_le hp.2) le_rfl hb.1 (hb.2.trans hv1) le_rfl h1
      (c := v) ⟨hb.2.le, hv1⟩
    have h5 : c = t := hA.simple ⟨ha.1.trans hc.1, hc.2.le⟩ ⟨ht.1.le, ht.2⟩ (h3.trans hrun.symm)
    rw [← h5]; exact h4

theorem side_ite {y r : ℝ} {σ : Side} (h : 0 < σ.sign * (y - r)) : (if y < r then Side.left else Side.right) = σ := by
  cases σ <;> simp only [Side.sign, neg_one_mul, one_mul] at h
  · rw [ite_eq_left (by linarith)]
  · rw [ite_eq_right (by linarith)]

/-- **59.1 from the four steps.** -/
theorem assembly (h1 : ∀ K : ℝ, 4 < K → TrackStep K) (h2 : ∀ K : ℝ, 4 < K → InnerStep K) (h3 : ∀ k : ℝ, flowing k → TurnStep k)
    (h4 : ∀ k : ℝ, flowing k → FlowStep k) : IGBlueprint.Lib.Stm.n59_1 := by
  intro K w L hK hw hc hl
  have hk : flowing (dual K) := ⟨N15_1.dual_pos hK, N15_1.dual_lt_four hK⟩
  obtain ⟨C, hC, hF⟩ := h4 _ hk
  obtain ⟨b₀, h1⟩ := h1 K hK C hC w hw
  have key : ∀ d ∈ L, ∀ e ∈ L, ∀ᵐ g ∂w.field K, ∀ s : Side, d.available K w g → e.available K w g → sameTail K w g d e s := by
    intro d hd e he
    have both : (∀ s : Side, ∀ᵐ g ∂w.field K, d.available K w g → e.available K w g → sameTail K w g d e s) →
        ∀ᵐ g ∂w.field K, ∀ s : Side, d.available K w g → e.available K w g → sameTail K w g d e s := fun h => by
      filter_upwards [h .left, h .right] with g h1 h2 s
      cases s
      exacts [h1, h2]
    refine both fun s => ?_
    filter_upwards [h1 d (hl d hd) s, h1 e (hl e he) s, h2 K hK w hw d e (hl d hd) (hl e he) s] with
      g a1 a2 a3 b1 b2
    have hA := a1 b1
    have hB := a2 b2
    have hah : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, Meet (d.front K w g s) (e.front K w g s) t v →
        Ahead (d.front K w g s) (e.front K w g s) t v := fun t ht v hv h =>
      ahead (h3 _ hk) hA hB (hF _ _ _ _ _ _ _ _ hA.simple hB.simple) (a3 b1 b2) ht hv h
    intro t v hcom
    set A := d.front K w g s
    set B := e.front K w g s
    obtain ⟨ht, hv, a, ha, b', hb, h, hop⟩ := hcom
    have hm : Meet A B t v := ⟨a, ha, b', hb, h⟩
    obtain ⟨e1, e2⟩ := tail_eq hA hB hah ht hv hm
    refine ⟨e1, e2, fun y hy hb => ?_⟩
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun e => by
      have h5 : A.run t = pole := by rw [e]; exact hA.finish
      exact OnePoint.coe_ne_infty _ (hy.symm.trans h5)
    have hv1 : v < 1 := lt_of_le_of_ne hv.2 fun e => by
      have h5 : B.run v = pole := by rw [e]; exact hB.finish
      exact OnePoint.coe_ne_infty _ ((hm.run ▸ hy : B.run v = realPt y).symm.trans h5)
    obtain ⟨σ, hσ⟩ := side_or (y := y) (r := d.root) fun e => hA.root t ⟨ht.1, ht1⟩ (e ▸ hy)
    have hσ' := side_eq (h3 _ hk) hA hB ⟨ht.1, ht1⟩ ⟨hv.1, hv1⟩ hm hy hσ
    have d1 : d.direction (A.run t) = σ := by
      show (if (value (A.run t)).re < _ then _ else _) = σ
      rw [hy]; exact side_ite hσ
    have d2 : e.direction (A.run t) = σ := by
      show (if (value (A.run t)).re < _ then _ else _) = σ
      rw [hy]; exact side_ite hσ'
    refine ⟨d1.trans d2.symm, ?_⟩
    rw [d1, d2]
    unfold Steps.reading Steps.moved
    simp only [sub_add_cancel]
  have : Countable L := hc.to_subtype
  have h5 : ∀ᵐ g ∂w.field K, ∀ d : L, ∀ e : L, ∀ s : Side, d.1.available K w g → e.1.available K w g → sameTail K w g d e s :=
    ae_all_iff.2 fun d => ae_all_iff.2 fun e => key d d.2 e e.2
  filter_upwards [h5] with g h6 d hd h7 e he h8 s
  exact h6 ⟨d, hd⟩ ⟨e, he⟩ s h7 h8

end IGBlueprint.Lib.N59_1Fin
