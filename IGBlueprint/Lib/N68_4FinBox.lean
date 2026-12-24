import IGBlueprint.Lib.N68_4FinInc

/-!
# Node 68.4: the winding of a pair of paths

`box P a b Q c d` is the increment of the logarithm of `P s - Q t` around the rectangle `[a, b] × [c, d]`. It is additive (`box_left`, `box_right`), zero for disjoint paths
(`box_disj`), stable under small changes (`box_near`), and the sum over two closed chains of paths is zero (`box_chain`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

/-- The winding of the pair of paths. -/
def box (P : ℝ → ℂ) (a b : ℝ) (Q : ℝ → ℂ) (c d : ℝ) : ℂ :=
  inc (fun s => P s - Q c) a b + inc (fun t => P b - Q t) c d - inc (fun s => P s - Q d) a b - inc (fun t => P a - Q t) c d

/-- The two paths are continuous, and an end of one of them is not on the other one. -/
structure Gd (P : ℝ → ℂ) (a b : ℝ) (Q : ℝ → ℂ) (c d : ℝ) : Prop where
  hab : a ≤ b
  hcd : c ≤ d
  cP : ContinuousOn P (Icc a b)
  cQ : ContinuousOn Q (Icc c d)
  p0 : ∀ t ∈ Icc c d, P a ≠ Q t
  p1 : ∀ t ∈ Icc c d, P b ≠ Q t
  q0 : ∀ s ∈ Icc a b, P s ≠ Q c
  q1 : ∀ s ∈ Icc a b, P s ≠ Q d

variable {P P' Q Q' : ℝ → ℂ} {a b c d m : ℝ}

theorem nz_left (hP : ContinuousOn P (Icc a b)) {w : ℂ} (h : ∀ s ∈ Icc a b, P s ≠ w) : Nz (fun s => P s - w) a b :=
  ⟨hP.sub continuousOn_const, fun s hs => sub_ne_zero.2 (h s hs)⟩

theorem nz_right (hQ : ContinuousOn Q (Icc c d)) {z : ℂ} (h : ∀ t ∈ Icc c d, z ≠ Q t) : Nz (fun t => z - Q t) c d :=
  ⟨continuousOn_const.sub hQ, fun t ht => sub_ne_zero.2 (h t ht)⟩

theorem Gd.n1 (h : Gd P a b Q c d) : Nz (fun s => P s - Q c) a b := nz_left h.cP h.q0
theorem Gd.n2 (h : Gd P a b Q c d) : Nz (fun t => P b - Q t) c d := nz_right h.cQ h.p1
theorem Gd.n3 (h : Gd P a b Q c d) : Nz (fun s => P s - Q d) a b := nz_left h.cP h.q1
theorem Gd.n4 (h : Gd P a b Q c d) : Nz (fun t => P a - Q t) c d := nz_right h.cQ h.p0

/-- Additive in the first path. -/
theorem box_left (h : Gd P a b Q c d) (ha : a ≤ m) (hb : m ≤ b) : box P a b Q c d = box P a m Q c d + box P m b Q c d := by
  simp only [box, ← inc_add h.n1 ha hb, ← inc_add h.n3 ha hb]
  ring

/-- Additive in the second path. -/
theorem box_right (h : Gd P a b Q c d) (hc : c ≤ m) (hd : m ≤ d) : box P a b Q c d = box P a b Q c m + box P a b Q m d := by
  simp only [box, ← inc_add h.n2 hc hd, ← inc_add h.n4 hc hd]
  ring

theorem Gd.swap (h : Gd P a b Q c d) : Gd Q c d P a b :=
  ⟨h.hcd, h.hab, h.cQ, h.cP, fun t ht => (h.q0 t ht).symm, fun t ht => (h.q1 t ht).symm, fun s hs => (h.p0 s hs).symm, fun s hs => (h.p1 s hs).symm⟩

theorem inc_flip {F G : ℝ → ℂ} (hab : a ≤ b) (h : Nz (fun s => F s - G s) a b) : inc (fun s => G s - F s) a b = inc (fun s => F s - G s) a b := by
  rw [← inc_neg h hab]
  simp only [neg_sub]

/-- Exchange of the two paths. -/
theorem box_swap (h : Gd P a b Q c d) : box Q c d P a b = -box P a b Q c d := by
  simp only [box]
  rw [inc_flip h.hab (F := P) (G := fun _ => Q c) h.n1, inc_flip h.hab (F := P) (G := fun _ => Q d) h.n3,
    inc_flip h.hcd (F := fun _ => P b) (G := Q) h.n2, inc_flip h.hcd (F := fun _ => P a) (G := Q) h.n4]
  ring

/-- The sum over two closed chains is zero (three pieces each). -/
theorem box_chain {P₁ P₂ P₃ Q₁ Q₂ Q₃ : ℝ → ℂ} {a₁ b₁ a₂ b₂ a₃ b₃ c₁ d₁ c₂ d₂ c₃ d₃ : ℝ}
    (p1 : P₁ b₁ = P₂ a₂) (p2 : P₂ b₂ = P₃ a₃) (p3 : P₃ b₃ = P₁ a₁) (q1 : Q₁ d₁ = Q₂ c₂) (q2 : Q₂ d₂ = Q₃ c₃) (q3 : Q₃ d₃ = Q₁ c₁) :
    box P₁ a₁ b₁ Q₁ c₁ d₁ + box P₁ a₁ b₁ Q₂ c₂ d₂ + box P₁ a₁ b₁ Q₃ c₃ d₃ +
    (box P₂ a₂ b₂ Q₁ c₁ d₁ + box P₂ a₂ b₂ Q₂ c₂ d₂ + box P₂ a₂ b₂ Q₃ c₃ d₃) +
    (box P₃ a₃ b₃ Q₁ c₁ d₁ + box P₃ a₃ b₃ Q₂ c₂ d₂ + box P₃ a₃ b₃ Q₃ c₃ d₃) = 0 := by
  simp only [box, p1, p2, p3, q1, q2, q3]
  ring

/-- A closed chain of two paths against one path: the difference of the two indices. -/
theorem box_loop {P₁ P₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ} (p1 : P₁ b₁ = P₂ a₂) (p2 : P₂ b₂ = P₁ a₁) :
    box P₁ a₁ b₁ Q c d + box P₂ a₂ b₂ Q c d = (inc (fun s => P₁ s - Q c) a₁ b₁ + inc (fun s => P₂ s - Q c) a₂ b₂) -
      (inc (fun s => P₁ s - Q d) a₁ b₁ + inc (fun s => P₂ s - Q d) a₂ b₂) := by
  simp only [box, p1, p2]
  ring

theorem disj_gd (hab : a ≤ b) (hcd : c ≤ d) (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc c d)) (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, P s ≠ Q t) :
    Gd P a b Q c d :=
  ⟨hab, hcd, hP, hQ, h a (left_mem_Icc.2 hab), h b (right_mem_Icc.2 hab), fun s hs => h s hs c (left_mem_Icc.2 hcd), fun s hs => h s hs d (right_mem_Icc.2 hcd)⟩

/-- **From a logarithm on the square.** -/
theorem box_of_log {L : ℝ × ℝ → ℂ} (hab : a ≤ b) (hcd : c ≤ d) (hL : ContinuousOn L (Icc a b ×ˢ Icc c d))
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, Complex.exp (L (s, t)) = P s - Q t) : box P a b Q c d = 0 := by
  have ha := left_mem_Icc.2 hab
  have hb := right_mem_Icc.2 hab
  have hc := left_mem_Icc.2 hcd
  have hd := right_mem_Icc.2 hcd
  have e1 : ∀ t ∈ Icc c d, IsLog (fun s => P s - Q t) (fun s => L (s, t)) a b := fun t ht =>
    ⟨hL.comp (by fun_prop) fun s hs => ⟨hs, ht⟩, fun s hs => h s hs t ht⟩
  have e2 : ∀ s ∈ Icc a b, IsLog (fun t => P s - Q t) (fun t => L (s, t)) c d := fun s hs =>
    ⟨hL.comp (by fun_prop) fun t ht => ⟨hs, ht⟩, fun t ht => h s hs t ht⟩
  rw [box, inc_eq (e1 c hc) hab, inc_eq (e1 d hd) hab, inc_eq (e2 b hb) hcd, inc_eq (e2 a ha) hcd]
  ring

/-- **Disjoint paths do not wind around each other.** -/
theorem box_disj (hab : a ≤ b) (hcd : c ≤ d) (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc c d)) (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d, P s ≠ Q t) :
    box P a b Q c d = 0 := by
  obtain ⟨L, h1, h2⟩ := log_open (E := ℝ × ℝ) (F := fun p => P (cl a b p.1) - Q (cl c d p.2)) isOpen_univ convex_univ
    (((comp_cl hab hP).comp continuous_fst).sub ((comp_cl hcd hQ).comp continuous_snd)).continuousOn
    fun p _ => sub_ne_zero.2 (h _ (cl_mem hab _) _ (cl_mem hcd _))
  refine box_of_log hab hcd (h1.mono (subset_univ _)) fun s hs t ht => ?_
  rw [h2 _ (mem_univ _)]
  simp only [cl_of hs, cl_of ht]

/-- **Change by a function with a logarithm on the square.** -/
theorem box_ratio {L : ℝ × ℝ → ℂ} (h : Gd P a b Q c d) (h' : Gd P' a b Q' c d) (hL : ContinuousOn L (Icc a b ×ˢ Icc c d))
    (hc : ∀ s ∈ Icc a b, P' s - Q' c = (P s - Q c) * Complex.exp (L (s, c))) (hd : ∀ s ∈ Icc a b, P' s - Q' d = (P s - Q d) * Complex.exp (L (s, d)))
    (ha : ∀ t ∈ Icc c d, P' a - Q' t = (P a - Q t) * Complex.exp (L (a, t))) (hb : ∀ t ∈ Icc c d, P' b - Q' t = (P b - Q t) * Complex.exp (L (b, t))) :
    box P' a b Q' c d = box P a b Q c d := by
  have e1 : ∀ t ∈ Icc c d, IsLog (fun s => Complex.exp (L (s, t))) (fun s => L (s, t)) a b := fun t ht =>
    ⟨hL.comp (by fun_prop) fun s hs => ⟨hs, ht⟩, fun s hs => rfl⟩
  have e2 : ∀ s ∈ Icc a b, IsLog (fun t => Complex.exp (L (s, t))) (fun t => L (s, t)) c d := fun s hs =>
    ⟨hL.comp (by fun_prop) fun t ht => ⟨hs, ht⟩, fun t ht => rfl⟩
  have k1 := e1 c (left_mem_Icc.2 h.hcd)
  have k2 := e1 d (right_mem_Icc.2 h.hcd)
  have k3 := e2 a (left_mem_Icc.2 h.hab)
  have k4 := e2 b (right_mem_Icc.2 h.hab)
  rw [box, inc_congr h.hab h'.n1 hc, inc_congr h.hab h'.n3 hd, inc_congr h.hcd h'.n4 ha, inc_congr h.hcd h'.n2 hb,
    inc_mul h.n1 k1.nz h.hab, inc_mul h.n3 k2.nz h.hab, inc_mul h.n4 k3.nz h.hcd, inc_mul h.n2 k4.nz h.hcd,
    inc_eq k1 h.hab, inc_eq k2 h.hab, inc_eq k3 h.hcd, inc_eq k4 h.hcd, box]
  ring

/-- **Small changes.** -/
theorem box_near (h : Gd P a b Q c d) (hP : ContinuousOn P' (Icc a b)) (hQ : ContinuousOn Q' (Icc c d))
    (hc : ∀ s ∈ Icc a b, ‖(P' s - Q' c) - (P s - Q c)‖ < ‖P s - Q c‖) (hd : ∀ s ∈ Icc a b, ‖(P' s - Q' d) - (P s - Q d)‖ < ‖P s - Q d‖)
    (ha : ∀ t ∈ Icc c d, ‖(P' a - Q' t) - (P a - Q t)‖ < ‖P a - Q t‖) (hb : ∀ t ∈ Icc c d, ‖(P' b - Q' t) - (P b - Q t)‖ < ‖P b - Q t‖) :
    Gd P' a b Q' c d ∧ box P' a b Q' c d = box P a b Q c d := by
  have key : ∀ x y : ℂ, ‖x - y‖ < ‖y‖ → x ≠ 0 := fun x y h' e => by rw [e, zero_sub, norm_neg] at h'; exact lt_irrefl _ h'
  refine ⟨⟨h.hab, h.hcd, hP, hQ, fun t ht => sub_ne_zero.1 (key _ _ (ha t ht)), fun t ht => sub_ne_zero.1 (key _ _ (hb t ht)),
    fun s hs => sub_ne_zero.1 (key _ _ (hc s hs)), fun s hs => sub_ne_zero.1 (key _ _ (hd s hs))⟩, ?_⟩
  have k1 := inc_near (δ := fun s => P' s - Q' c) h.hab h.n1 (hP.sub continuousOn_const) hc
  have k2 := inc_near (δ := fun s => P' s - Q' d) h.hab h.n3 (hP.sub continuousOn_const) hd
  have k3 := inc_near (δ := fun t => P' a - Q' t) h.hcd h.n4 (continuousOn_const.sub hQ) ha
  have k4 := inc_near (δ := fun t => P' b - Q' t) h.hcd h.n2 (continuousOn_const.sub hQ) hb
  simp only [box]
  linear_combination k1 - k2 - k3 + k4

/-- The winding is a whole number of turns. -/
theorem box_int (h : Gd P a b Q c d) : ∃ n : ℤ, box P a b Q c d = n * (2 * π * Complex.I) := by
  refine Complex.exp_eq_one_iff.1 ?_
  have ha := left_mem_Icc.2 h.hab
  have hb := right_mem_Icc.2 h.hab
  have h1 := h.n1.2 a ha
  have h2 := h.n1.2 b hb
  have h3 := h.n3.2 a ha
  have h4 := h.n3.2 b hb
  simp only at h1 h2 h3 h4
  rw [box, Complex.exp_sub, Complex.exp_sub, Complex.exp_add, inc_exp h.n1 h.hab, inc_exp h.n2 h.hcd, inc_exp h.n3 h.hab, inc_exp h.n4 h.hcd]
  field_simp

end IGBlueprint.Lib.N68_4Fin
