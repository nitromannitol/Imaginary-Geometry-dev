import IGBlueprint.Lib.N28_2P5Core
import IGBlueprint.Lib.N28_2P5Nest
import IGBlueprint.Lib.N28_2P8aBase
import IGBlueprint.Lib.N28_2FinPerLand
import IGBlueprint.Lib.N28_2FinPerSpot
import IGBlueprint.Lib.N21_2FinPull
import IGBlueprint.Lib.N21_2FinModA

/-!
# Node 34.4, the reading at a bounce: the landing step

Two samples whose fields agree in a window up to a constant, two rays `c₁`, `c₂` which agree until `s` and `t`, where
they hit a wall `a₁`, `a₂`. If there are corners at contact times just before (the same disc, wall and arc for both),
then by `PairLand` both rays land there and are read from the field, in one chart. The fields agree in the cell, so
they ride one curve, and the curve goes beyond the contact. So the rays agree a little longer (`bounce_land`).

No contact times are excluded: `s` may be a limit of contacts, because the nest is chosen after the chart and holds the
whole path up to a time after `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function

namespace IGBlueprint.Lib.N34_4

open IGBlueprint IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N27_5Fin IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_2FinPer
  IGBlueprint.Lib.N28_2P5

/-- **One sample's frame**: the wall `a` and the ray `c` cut at rational times, the first contact `t'` of the frame,
at which `c` lands in an arbitrarily small region, and the contact time `q` in question. -/
structure Framed (a c : Passage) (s₀ s₁ t₀ t₁ : ℚ) (T s' t' q : ℝ) : Prop where
  frm : ∃ D₀ ∈ regions, Bornology.IsBounded D₀ ∧ closure D₀ ⊆ points (⊤ : Window) ∧ Frm D₀ a c s₀ s₁ t₀ t₁
  hT : T ∈ Ioo (t₀ : ℝ) t₁
  endp : a.pos s₁ ∉ c.pos '' Icc (t₀ : ℝ) T
  hs : s' ∈ Ioo (s₀ : ℝ) s₁
  ht : t' ∈ Ioc (t₀ : ℝ) T
  meet : a.pos s' = c.pos t'
  first : ∀ v ∈ Ioo (t₀ : ℝ) t', c.pos v ∉ a.pos '' Icc (s₀ : ℝ) s₁
  time : q ∈ Icc (t₀ : ℝ) T
  hit : c.pos q ∈ a.pos '' Icc (s₀ : ℝ) s₁
  land : ∀ δ > 0, ∃ D ∈ regions, D ⊆ ball (c.pos t') δ ∧ ∃ N ∈ Kn, ∃ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
    Lands D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) t') (ratC i) N e c.pos t' χ

/-- **One sample's corner** at a contact time `τ` before `q`, with the path followed until a time `b` after `q`.
`Wc`, `Γ`, `E`, `j` are the same for both samples, and in `D` the wall `Wc` is the frame's wall up to `τ`. -/
structure Touch (D Wc Γ E : Set ℂ) (j : ℝ → ℂ) (a c : Passage) (s₀ s₁ t₀ : ℚ) (t' τ q b : ℝ) : Prop where
  corner : Corner D Wc Γ E j c.pos τ b
  after : t' ≤ τ
  le : τ ≤ q
  lt : q < b
  cut : D \ Wc = D \ (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) τ)
  arc : j '' Ioo (-1) 1 ⊆ a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) τ
  hit : c.pos τ ∈ a.pos '' Icc (s₀ : ℝ) s₁
  gap : ∃ r ∈ Ico (t₀ : ℝ) τ, ∀ v ∈ Ioo r τ, c.pos v ∉ a.pos '' Icc (s₀ : ℝ) s₁
  past : ∃ ξ : ℝ → ℝ, Tendsto ξ (𝓝[<] τ) (𝓝[<] 0) ∧ ∀ᶠ v in 𝓝[<] τ, j (ξ v) = c.pos v
  enters : ∃ᶠ v in 𝓝[>] τ, c.pos v ∈ E ∧ c.pos v ∉ Wc

/-- Two paths of one corner are one path: the first, back to the corner, then the second. -/
theorem corner_concat {D W Γ E : Set ℂ} {j p₁ p₂ : ℝ → ℂ} {τ₁ τ₂ b₁ b₂ : ℝ} (h₁ : Corner D W Γ E j p₁ τ₁ b₁)
    (h₂ : Corner D W Γ E j p₂ τ₂ b₂) :
    ∃ p : ℝ → ℂ, Corner D W Γ E j p τ₁ (b₁ + (b₁ - τ₁) + (b₂ - τ₂)) ∧ EqOn p p₁ (Icc τ₁ b₁) ∧
      ∀ v ∈ Icc τ₂ b₂, p (b₁ + (b₁ - τ₁) + (v - τ₂)) = p₂ v := by
  have l1 := h₁.lt
  have l2 := h₂.lt
  set M := b₁ + (b₁ - τ₁) with hM
  set p : ℝ → ℂ := fun v => if v ≤ b₁ then p₁ v else if v ≤ M then p₁ (2 * b₁ - v) else p₂ (τ₂ + (v - M)) with hp
  have e1 : EqOn p p₁ (Icc τ₁ b₁) := fun v hv => ite_eq_left hv.2
  have e2 : EqOn p (fun v => p₁ (2 * b₁ - v)) (Icc b₁ M) := fun v hv => by
    rcases hv.1.lt_or_eq with h | h
    · simp only [hp, ite_eq_right h.not_ge, ite_eq_left hv.2]
    · simp only [hp, ← h, le_refl, ite_true]
      congr 1
      ring
  have pM : p M = j 0 := by
    have h := e2 (right_mem_Icc.2 (by linarith : b₁ ≤ M))
    rw [h]
    show p₁ (2 * b₁ - M) = j 0
    rw [show 2 * b₁ - M = τ₁ by rw [hM]; ring]
    exact h₁.p0
  have e3 : ∀ v, M ≤ v → p v = p₂ (τ₂ + (v - M)) := fun v hv => by
    rcases hv.lt_or_eq with h | h
    · have h' : b₁ < v := by linarith
      simp only [hp, ite_eq_right h'.not_ge, ite_eq_right h.not_ge]
    · rw [← h, pM, sub_self, add_zero]
      exact h₂.p0.symm
  refine ⟨p, ?_, e1, fun v hv => by rw [e3 _ (by linarith [hv.1])]; congr 1; ring⟩
  refine
    { h₁ with
      lt := by linarith
      pc := ?_
      p0 := (e1 ⟨le_rfl, l1.le⟩).trans h₁.p0
      pm := fun v hv => ?_ }
  · have c1 : ContinuousOn p (Icc τ₁ b₁) := h₁.pc.congr e1
    have c2 : ContinuousOn p (Icc b₁ M) := by
      refine (h₁.pc.comp (by fun_prop : Continuous fun v : ℝ => 2 * b₁ - v).continuousOn fun v hv => ?_).congr e2
      exact ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have c3 : ContinuousOn p (Icc M (M + (b₂ - τ₂))) := by
      refine (h₂.pc.comp (by fun_prop : Continuous fun v : ℝ => τ₂ + (v - M)).continuousOn fun v hv => ?_).congr
        fun v hv => e3 v hv.1
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have c12 := c1.union_of_isClosed c2 isClosed_Icc isClosed_Icc
    rw [Icc_union_Icc_eq_Icc l1.le (by linarith : b₁ ≤ M)] at c12
    have c := c12.union_of_isClosed c3 isClosed_Icc isClosed_Icc
    rwa [Icc_union_Icc_eq_Icc (by linarith : τ₁ ≤ M) (by linarith)] at c
  · by_cases h : v ≤ b₁
    · rw [e1 ⟨hv.1.le, h⟩]
      exact h₁.pm v ⟨hv.1, h⟩
    by_cases h' : v ≤ M
    · rw [e2 ⟨(not_le.1 h).le, h'⟩]
      dsimp only
      rcases (show τ₁ ≤ 2 * b₁ - v by linarith).lt_or_eq with h3 | h3
      · exact h₁.pm _ ⟨h3, by linarith [not_le.1 h]⟩
      · have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
        rw [← h3, h₁.p0]
        exact ⟨h₁.jD 0 h0, Or.inr (mem_image_of_mem j h0)⟩
    · rw [e3 v (not_le.1 h').le]
      exact h₂.pm _ ⟨by linarith [not_le.1 h'], by linarith [hv.2]⟩

/-- The constants of the field pass to the reading. -/
theorem landRead_twin {k : ℝ} {N : Nest} (hN : N.valid) {e : Side} {χ : ℂ → ℂ} {α : ℂ → ℝ}
    (hd : DifferentiableOn ℂ χ H) (hi : InjOn χ H) {W : Window} (hm : MapsTo χ H (points W)) (hα : Lift H χ α)
    {h₁ h₂ : PlaneField} {K : ℝ} (hW : restrictField W h₂ = shift (restrictField W h₁) K) {p : ℝ → ℂ} {τ τ' : ℝ}
    (h : LandRead k N e χ α h₂ p τ τ') : LandRead k N e χ α h₁ p τ τ' := by
  have hs : ∀ {V : Window} (g : Fld V) (a b : ℝ), shift (shift g a) b = shift g (a + b) := fun g a b => by
    refine N21_2Fin.fld_ext fun φ => ?_
    simp only [N21_2Fin.shift_apply]
    ring
  have key : coordField N.middle.inside χ α (chi k) h₂ = shift (coordField N.middle.inside χ α (chi k) h₁) K := by
    rw [← N28_2P8a.chart_field (le_top : W ≤ ⊤) hN hd hi hm hα (chi k) h₂, hW,
      ← N28_2P8a.chart_field (le_top : W ≤ ⊤) hN hd hi hm hα (chi k) h₁]
    have hsub := N28_2P8a.middle_sub hN
    have := N21_2Fin.pullAdd_shift (V := N.middle.inside) (U := W) (f := χ) (hd.mono hsub) (hi.mono hsub)
      (hm.mono_left hsub) (g := fun z => -(chi k) * α z) (g' := fun z => -(chi k) * α z)
      (continuousOn_const.mul (hα.1.mono hsub)) K 0 (fun z _ => by simp) (restrictField W h₁)
    rw [sub_zero] at this
    exact this
  obtain ⟨v, c, hv, h'⟩ := h
  refine ⟨v, K + c, hv, ?_⟩
  rw [← hs, ← key]
  exact h'

/-- A corner and its chart give the landing of the frame. -/
theorem lands_of_touch {D Wc Γ E : Set ℂ} {j : ℝ → ℂ} {a c : Passage} {s₀ s₁ t₀ : ℚ} {t' τ q b : ℝ}
    (X : Touch D Wc Γ E j a c s₀ s₁ t₀ t' τ q b) {u : ℂ} {N : Nest} (hN : N.valid) {e : Side} {χ : ℂ → ℂ}
    (hd : DifferentiableOn ℂ χ H) (hbij : BijOn χ H (cellOf D Wc u)) (hbase : χ Complex.I = u)
    (hcont : ContinuousOn χ (closure (points N.outer.inside))) (hin : InjOn χ (closure (points N.outer.inside)))
    (hmaps : ∀ w ∈ closure (points N.outer.inside), χ w ∈ cellOf D Wc u ∨ χ w ∈ j '' Ioo (-1) 1)
    (hflat : ∀ x ∈ N.outer.flat, χ x ∈ j '' Ioo (-1) 1) {xr : ℝ → ℝ} {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (hxc : ContinuousOn xr (Icc (-ρ) ρ)) (hx0 : xr 0 = 0) (hxray : ∀ r ∈ Ico (-ρ) 0, xr r ∈ e.opp.ray)
    (hxj : ∀ r ∈ Icc (-ρ) ρ, χ (xr r) = j r) {y : ℝ → ℂ} (hyc : ContinuousOn y (Icc τ b)) (hy0 : y τ = 0)
    (hy : ∀ v ∈ Icc τ b, 0 ≤ (y v).im ∧ χ (y v) = c.pos v ∧ y v ∈ closure (points N.inner.inside) ∧
      y v ∉ value '' N.inner.edge.trace) :
    Lands D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) τ) u N e c.pos τ χ := by
  have τb : τ < b := lt_of_le_of_lt X.le X.lt
  have hcell : cellOf D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) τ) u = cellOf D Wc u := by
    unfold cellOf
    rw [X.cut]
  refine
    { holo := hd
      bij := hcell ▸ hbij
      base := hbase
      cont := hcont
      inj := hin
      maps := fun w hw => ?_
      wall := fun x hx => X.arc (hflat x hx)
      back := ?_
      fwd := ?_
      enters := ?_ }
  · rcases hmaps w hw with h | ⟨r, hr, h⟩
    · exact (connectedComponentIn_subset _ _ h).1
    · exact h ▸ X.corner.jD r hr
  · obtain ⟨ξ, hξ, hξj⟩ := X.past
    have hξ0 : Tendsto ξ (𝓝[<] τ) (𝓝 0) := hξ.mono_right nhdsWithin_le_nhds
    have hI : ∀ᶠ v in 𝓝[<] τ, ξ v ∈ Icc (-ρ) ρ := hξ0.eventually (Icc_mem_nhds (neg_lt_zero.2 hρ.1) hρ.1)
    refine ⟨fun v => xr (ξ v), ?_, ?_⟩
    · have h := (hxc 0 ⟨(neg_lt_zero.2 hρ.1).le, hρ.1.le⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hξ0, hI⟩)
      rwa [hx0] at h
    · filter_upwards [hξj, hξ.eventually self_mem_nhdsWithin, hI] with v h1 h2 h3
      exact ⟨hxray _ ⟨h3.1, h2⟩, by rw [hxj _ h3, h1]⟩
  · have le : 𝓝[>] τ ≤ 𝓝[Icc τ b] τ := by
      rw [← nhdsWithin_Ioc_eq_nhdsGT τb]
      exact nhdsWithin_mono _ Ioc_subset_Icc_self
    refine ⟨y, hy0 ▸ (hyc τ (left_mem_Icc.2 τb.le)).tendsto.mono_left le, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT τb] with v hv
    have h := hy v (Ioc_subset_Icc_self hv)
    refine ⟨?_, h.2.1⟩
    rw [show H = {z : ℂ | 0 < z.im} from rfl, Complex.closure_setOfPred_lt_im]
    exact h.1
  · refine (X.enters.and_eventually (Ioc_mem_nhdsGT τb)).mono fun v hv => ?_
    obtain ⟨⟨-, hW⟩, hv⟩ := hv
    have h := hy v (Ioc_subset_Icc_self hv)
    rw [hcell, ← h.2.1]
    rcases hmaps _ (inner_sub_outer hN h.2.2.1) with h' | ⟨r, hr, h'⟩
    · exact h'
    · refine absurd ?_ hW
      rw [← h.2.1, ← h']
      exact X.corner.sub (X.corner.jΓ r (Ioo_subset_Icc_self hr))

/-- **The landing step at a bounce.** See the head of the file. -/
theorem bounce_land {k : ℝ} (hk : flowing k) {h₁ h₂ : PlaneField} {a₁ a₂ c₁ c₂ : Passage}
    (hp₁ : PairLand Kn k h₁ a₁ c₁) (hp₂ : PairLand Kn k h₂ a₂ c₂) {W : Window} {K : ℝ}
    (hW : restrictField W h₂ = shift (restrictField W h₁) K) {s t : ℝ} (σ : Iic s ≃o Iic t)
    (hσ : ∀ r : Iic s, c₂.pos (σ r) = c₁.pos r) {s₀ s₁ t₀ t₁ u₀ u₁ v₀ v₁ : ℚ} {T₁ T₂ s' t' s'' t'' : ℝ}
    (F₁ : Framed a₁ c₁ s₀ s₁ t₀ t₁ T₁ s' t' s) (F₂ : Framed a₂ c₂ u₀ u₁ v₀ v₁ T₂ s'' t'' t)
    (near : ∀ δ > 0, ∃ (τ₁ τ₂ b₁ b₂ : ℝ) (D Wc Γ E : Set ℂ) (j : ℝ → ℂ), D ∈ regions ∧ D ⊆ ball (c₁.pos s) δ ∧
      D ∩ E ⊆ points W ∧ (∀ h : τ₁ ≤ s, (σ ⟨τ₁, h⟩ : ℝ) = τ₂) ∧ InjOn c₁.pos (Icc τ₁ b₁) ∧
      Touch D Wc Γ E j a₁ c₁ s₀ s₁ t₀ t' τ₁ s b₁ ∧ Touch D Wc Γ E j a₂ c₂ u₀ u₁ v₀ t'' τ₂ t b₂) :
    ∃ s₂ > s, ∃ t₂ > t, ∃ σ' : Iic s₂ ≃o Iic t₂, ∀ r : Iic s₂, c₂.pos (σ' r) = c₁.pos r := by
  have hQ : c₂.pos t = c₁.pos s := by
    have h := hσ ⊤
    rw [OrderIso.map_top] at h
    exact h
  -- the two neighbourhoods of the overlaps
  obtain ⟨D₁, hD₁, hD₁b, hD₁U, hF₁⟩ := F₁.frm
  obtain ⟨D₂, hD₂, hD₂b, hD₂U, hF₂⟩ := F₂.frm
  obtain ⟨B₁, hB₁o, hB₁s, -, cl₁⟩ := hp₁ D₁ hD₁ hD₁b hD₁U s₀ s₁ t₀ t₁ hF₁ T₁ F₁.hT F₁.endp s' F₁.hs t' F₁.ht F₁.meet
    F₁.first
  obtain ⟨B₂, hB₂o, hB₂s, -, cl₂⟩ := hp₂ D₂ hD₂ hD₂b hD₂U u₀ u₁ v₀ v₁ hF₂ T₂ F₂.hT F₂.endp s'' F₂.hs t'' F₂.ht
    F₂.meet F₂.first
  have premise : ∀ {a c : Passage} {s₀ s₁ t₀ t₁ : ℚ} {T s' t' q : ℝ} (F : Framed a c s₀ s₁ t₀ t₁ T s' t' q)
      {B : Set ℂ}, IsOpen B → a.pos '' Icc (s₀ : ℝ) s₁ ∩ c.pos '' Icc (t₀ : ℝ) T ⊆ B →
      ∃ D ∈ regions, D ⊆ B ∧ ∃ N ∈ Kn, ∃ (i : ℚ × ℚ) (e : Side) (χ : ℂ → ℂ),
        Lands D (a.pos '' Ioc (s₀ : ℝ) s₁ ∪ c.pos '' Ioc (t₀ : ℝ) t') (ratC i) N e c.pos t' χ := by
    intro a c s₀ s₁ t₀ t₁ T s' t' q F B hBo hBs
    have hP : c.pos t' ∈ B :=
      hBs ⟨⟨s', Ioo_subset_Icc_self F.hs, F.meet⟩, t', ⟨F.ht.1.le, F.ht.2⟩, rfl⟩
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.1 hBo _ hP
    obtain ⟨D, hD, hDs, h⟩ := F.land δ hδ
    exact ⟨D, hD, hDs.trans hδs, h⟩
  have c1 := cl₁ (premise F₁ hB₁o hB₁s)
  have c2 := cl₂ (premise F₂ hB₂o hB₂s)
  obtain ⟨δ₁, hδ₁, hδ₁s⟩ := Metric.isOpen_iff.1 hB₁o (c₁.pos s) (hB₁s ⟨F₁.hit, s, F₁.time, rfl⟩)
  obtain ⟨δ₂, hδ₂, hδ₂s⟩ := Metric.isOpen_iff.1 hB₂o (c₁.pos s) (hQ ▸ hB₂s ⟨F₂.hit, t, F₂.time, rfl⟩)
  obtain ⟨τ₁, τ₂, b₁, b₂, D, Wc, Γ, E, j, Dr, Dsub, DW, hστ, hinj, X₁, X₂⟩ := near (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have τ1s : τ₁ ≤ s := X₁.le
  have στ := hστ τ1s
  have τ1b : τ₁ < b₁ := lt_of_le_of_lt X₁.le X₁.lt
  have τ2b : τ₂ < b₂ := lt_of_le_of_lt X₂.le X₂.lt
  -- one chart for both paths
  obtain ⟨p, hC, hp1, hp2⟩ := corner_concat X₁.corner X₂.corner
  obtain ⟨i, e, N, hN, χ, hu, huE, hd, hbij, hbase, hcont, hin, hmaps, hflat,
    ⟨xr, ρ, hρ, hxc, hx0, hxray, hxj⟩, ⟨y, hyc, hy0, hy⟩, -⟩ := hC.chart
  have hNv := Kn_valid N hN
  set M := b₁ + (b₁ - τ₁) with hM
  have sub1 : Icc τ₁ b₁ ⊆ Icc τ₁ (M + (b₂ - τ₂)) := Icc_subset_Icc le_rfl (by linarith)
  have mem2 : ∀ v ∈ Icc τ₂ b₂, M + (v - τ₂) ∈ Icc τ₁ (M + (b₂ - τ₂)) := fun v hv =>
    ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have y1 : ∀ v ∈ Icc τ₁ b₁, 0 ≤ (y v).im ∧ χ (y v) = c₁.pos v ∧ y v ∈ closure (points N.inner.inside) ∧
      y v ∉ value '' N.inner.edge.trace := fun v hv =>
    ⟨(hy v (sub1 hv)).1, (hy v (sub1 hv)).2.1.trans (hp1 hv), (hy v (sub1 hv)).2.2⟩
  set y₂ : ℝ → ℂ := fun v => y (M + (v - τ₂)) with hy₂d
  have y2 : ∀ v ∈ Icc τ₂ b₂, 0 ≤ (y₂ v).im ∧ χ (y₂ v) = c₂.pos v ∧ y₂ v ∈ closure (points N.inner.inside) ∧
      y₂ v ∉ value '' N.inner.edge.trace := fun v hv =>
    ⟨(hy _ (mem2 v hv)).1, (hy _ (mem2 v hv)).2.1.trans (hp2 v hv), (hy _ (mem2 v hv)).2.2⟩
  have y2c : ContinuousOn y₂ (Icc τ₂ b₂) :=
    hyc.comp (by fun_prop : Continuous fun v : ℝ => M + (v - τ₂)).continuousOn mem2
  have y20 : y₂ τ₂ = 0 := by
    have h2 := y2 τ₂ (left_mem_Icc.2 τ2b.le)
    have h1 := y1 τ₁ (left_mem_Icc.2 τ1b.le)
    rw [← hy0]
    refine hin (inner_sub_outer hNv h2.2.2.1) (inner_sub_outer hNv h1.2.2.1) ?_
    rw [h2.2.1, h1.2.1, X₂.corner.p0, X₁.corner.p0]
  have L₁ := lands_of_touch X₁ hNv hd hbij hbase hcont hin hmaps hflat hρ hxc hx0 hxray hxj (hyc.mono sub1) hy0 y1
  have L₂ := lands_of_touch X₂ hNv hd hbij hbase hcont hin hmaps hflat hρ hxc hx0 hxray hxj y2c y20 y2
  obtain ⟨α, hα⟩ := N28_2P8a.exists_lift hd hbij.injOn
  obtain ⟨τ₁', -, R₁⟩ := c1 D Dr (Dsub.trans ((ball_subset_ball (min_le_left _ _)).trans hδ₁s)) N hN i e τ₁
    ⟨X₁.after, X₁.le.trans F₁.time.2⟩ X₁.hit X₁.gap χ α L₁ hα
  obtain ⟨τ₂', -, R₂⟩ := c2 D Dr (Dsub.trans ((ball_subset_ball (min_le_right _ _)).trans hδ₂s)) N hN i e τ₂
    ⟨X₂.after, X₂.le.trans F₂.time.2⟩ X₂.hit X₂.gap χ α L₂ hα
  have hm : MapsTo χ H (points W) := fun z hz => by
    have h := hbij.mapsTo hz
    exact DW ⟨(connectedComponentIn_subset _ _ h).1, hC.cell_sub hu huE h⟩
  obtain ⟨cu, r₁, r₂⟩ := N28_2P1.same_curve hk hNv R₁ (landRead_twin hNv hd hbij.injOn hm hα hW R₂)
  obtain ⟨ρ₁, ρ₁c, ρ₁m, ρ₁0, ρ₁1, ρ₁p⟩ := r₁.clock
  obtain ⟨ρ₂, ρ₂c, ρ₂m, ρ₂0, ρ₂1, ρ₂p⟩ := r₂.clock
  set g : ℝ → ℂ := fun l => value (cu.run l) with hg
  have gin : ∀ l ∈ Icc (0 : ℝ) 1, g l ∈ closure (points N.outer.inside) := fun l hl =>
    inner_sub_outer hNv (r₁.inside l hl)
  -- the ride goes beyond the path
  have long : ∀ (c : ℝ → ℂ) (z : ℝ → ℂ) (τ b τ' : ℝ) (ρ : ℝ → ℝ), τ < τ' → ρ τ' = 1 →
      c τ' = χ (g (ρ τ')) → (∀ v ∈ Icc τ b, χ (z v) = c v ∧ z v ∈ closure (points N.inner.inside) ∧
        z v ∉ value '' N.inner.edge.trace) → b < τ' := by
    intro c z τ b τ' ρ h1 h2 h3 h4
    by_contra h
    have h5 := h4 τ' ⟨h1.le, not_lt.1 h⟩
    have e : g 1 = z τ' := by
      refine hin (gin 1 (right_mem_Icc.2 zero_le_one)) (inner_sub_outer hNv h5.2.1) ?_
      rw [h5.1, h3, h2]
    exact h5.2.2 ⟨cu.finish, r₁.last, e⟩
  have b1' : b₁ < τ₁' := long c₁.pos y τ₁ b₁ τ₁' ρ₁ r₁.lt ρ₁1 (ρ₁p τ₁' (right_mem_Icc.2 r₁.lt.le))
    fun v hv => ⟨(y1 v hv).2.1, (y1 v hv).2.2⟩
  have b2' : b₂ < τ₂' := long c₂.pos y₂ τ₂ b₂ τ₂' ρ₂ r₂.lt ρ₂1 (ρ₂p τ₂' (right_mem_Icc.2 r₂.lt.le))
    fun v hv => ⟨(y2 v hv).2.1, (y2 v hv).2.2⟩
  have I1 : Icc τ₁ b₁ ⊆ Icc τ₁ τ₁' := Icc_subset_Icc le_rfl b1'.le
  have I2 : Icc τ₂ b₂ ⊆ Icc τ₂ τ₂' := Icc_subset_Icc le_rfl b2'.le
  have R1m : ∀ v ∈ Icc τ₁ τ₁', ρ₁ v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨ρ₁0 ▸ ρ₁m.monotoneOn (left_mem_Icc.2 r₁.lt.le) hv hv.1,
      ρ₁1 ▸ ρ₁m.monotoneOn hv (right_mem_Icc.2 r₁.lt.le) hv.2⟩
  set Λ := ρ₁ b₁ with hΛ
  have b1m : b₁ ∈ Icc τ₁ τ₁' := I1 (right_mem_Icc.2 τ1b.le)
  have sm : s ∈ Icc τ₁ b₁ := ⟨τ1s, X₁.lt.le⟩
  have sΛ : ρ₁ s < Λ := ρ₁m (I1 sm) b1m X₁.lt
  have gi : InjOn g (Icc 0 Λ) := by
    have hon : ∀ l ∈ Icc (0 : ℝ) Λ, ∃ v ∈ Icc τ₁ b₁, ρ₁ v = l := fun l hl => by
      have h := intermediate_value_Icc τ1b.le (ρ₁c.mono I1)
      rw [ρ₁0] at h
      exact h hl
    intro l hl m hm' h
    obtain ⟨v, hv, rfl⟩ := hon l hl
    obtain ⟨w, hw, rfl⟩ := hon m hm'
    have e : c₁.pos v = c₁.pos w := by
      rw [ρ₁p v (I1 hv), ρ₁p w (I1 hw)]
      exact congrArg χ h
    rw [hinj hv hw e]
  -- the clocks agree up to the contact
  set S : ℝ → ℝ := fun v => (σ ⟨min v s, mem_Iic.2 (min_le_right v s)⟩ : ℝ) with hS
  have Sc : Continuous S := continuous_subtype_val.comp
    (σ.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _))
  have Sv : ∀ v (h : v ≤ s), S v = σ ⟨v, h⟩ := fun v h => by
    simp only [hS]
    congr 2
    exact Subtype.ext (min_eq_left h)
  have Sτ : S τ₁ = τ₂ := (Sv τ₁ τ1s).trans στ
  have Ss : S s = t := by
    rw [Sv s le_rfl, show (⟨s, mem_Iic.2 le_rfl⟩ : Iic s) = ⊤ from rfl, OrderIso.map_top]
    rfl
  have Smem : ∀ v ∈ Icc τ₁ s, S v ∈ Icc τ₂ t := fun v hv => by
    rw [Sv v hv.2]
    refine ⟨?_, (σ ⟨v, hv.2⟩).2⟩
    rw [← στ]
    exact σ.monotone (show (⟨τ₁, τ1s⟩ : Iic s) ≤ ⟨v, hv.2⟩ from hv.1)
  have tb2 : Icc τ₂ t ⊆ Icc τ₂ b₂ := Icc_subset_Icc le_rfl X₂.lt.le
  have R2m : ∀ v ∈ Icc τ₂ τ₂', ρ₂ v ∈ Icc (0 : ℝ) 1 := fun v hv =>
    ⟨ρ₂0 ▸ ρ₂m.monotoneOn (left_mem_Icc.2 r₂.lt.le) hv hv.1,
      ρ₂1 ▸ ρ₂m.monotoneOn hv (right_mem_Icc.2 r₂.lt.le) hv.2⟩
  have same : ∀ v ∈ Icc τ₁ s, g (ρ₂ (S v)) = g (ρ₁ v) := fun v hv => by
    have h2 := I2 (tb2 (Smem v hv))
    have h1 := I1 (Icc_subset_Icc le_rfl X₁.lt.le hv)
    refine hin (gin _ (R2m _ h2)) (gin _ (R1m _ h1)) ?_
    have e : c₂.pos (S v) = c₁.pos v := by
      rw [Sv v hv.2]
      exact hσ ⟨v, hv.2⟩
    rw [ρ₂p _ h2, ρ₁p _ h1] at e
    exact e
  have fc : ContinuousOn (fun v => ρ₂ (S v)) (Icc τ₁ s) :=
    ρ₂c.comp Sc.continuousOn fun v hv => I2 (tb2 (Smem v hv))
  have f0 : ρ₂ (S τ₁) = 0 := by rw [Sτ, ρ₂0]
  have Λ0 : 0 ≤ Λ := (R1m _ b1m).1
  have under : ∀ v ∈ Icc τ₁ s, ρ₁ v ∈ Icc (0 : ℝ) Λ ∧ ρ₁ v ≤ ρ₁ s := fun v hv => by
    have h1 := I1 (Icc_subset_Icc le_rfl X₁.lt.le hv)
    have h2 := ρ₁m.monotoneOn h1 (I1 sm) hv.2
    exact ⟨⟨(R1m _ h1).1, h2.trans sΛ.le⟩, h2⟩
  have clock : ∀ v ∈ Icc τ₁ s, ρ₂ (S v) = ρ₁ v := by
    intro v hv
    have h0 := (R2m _ (I2 (tb2 (Smem v hv)))).1
    have hle : ρ₂ (S v) ≤ Λ := by
      by_contra h
      have hiv := intermediate_value_Icc hv.1 (fc.mono (Icc_subset_Icc le_rfl hv.2))
      obtain ⟨w, hw, he⟩ := hiv ⟨by show ρ₂ (S τ₁) ≤ Λ; rw [f0]; exact Λ0, (not_le.1 h).le⟩
      have hw' : w ∈ Icc τ₁ s := ⟨hw.1, hw.2.trans hv.2⟩
      have h1 := same w hw'
      simp only at he
      rw [he] at h1
      have := gi ⟨Λ0, le_rfl⟩ (under w hw').1 h1
      have := (under w hw').2
      linarith
    exact gi ⟨h0, hle⟩ (under v hv).1 (same v hv)
  have ts : ρ₂ t = ρ₁ s := by
    have := clock s (right_mem_Icc.2 τ1s)
    rwa [Ss] at this
  -- a little further
  have τ2t : τ₂ ≤ t := X₂.le
  have b2m : b₂ ∈ Icc τ₂ τ₂' := I2 (right_mem_Icc.2 τ2b.le)
  have tm : t ∈ Icc τ₂ τ₂' := I2 ⟨τ2t, X₂.lt.le⟩
  have tb : ρ₁ s < ρ₂ b₂ := ts ▸ ρ₂m tm b2m X₂.lt
  obtain ⟨l, hl1, hl2⟩ := exists_between (lt_min sΛ tb)
  have lΛ : l < Λ := hl2.trans_le (min_le_left _ _)
  have lb : l < ρ₂ b₂ := hl2.trans_le (min_le_right _ _)
  have J1 : Icc s b₁ ⊆ Icc τ₁ τ₁' := (Icc_subset_Icc τ1s le_rfl).trans I1
  have J2 : Icc t b₂ ⊆ Icc τ₂ τ₂' := (Icc_subset_Icc τ2t le_rfl).trans I2
  obtain ⟨s₂, hs₂, es₂⟩ := intermediate_value_Icc X₁.lt.le (ρ₁c.mono J1) ⟨hl1.le, lΛ.le⟩
  obtain ⟨t₂, ht₂, et₂⟩ := intermediate_value_Icc X₂.lt.le (ρ₂c.mono J2) ⟨ts.le.trans hl1.le, lb.le⟩
  have ss₂ : s < s₂ := lt_of_le_of_ne hs₂.1 fun h => hl1.ne (by rw [← es₂, h])
  have tt₂ : t < t₂ := lt_of_le_of_ne ht₂.1 fun h => hl1.ne (by rw [← ts, ← et₂, h])
  have K1 : Icc s s₂ ⊆ Icc τ₁ τ₁' := (Icc_subset_Icc le_rfl hs₂.2).trans J1
  have K2 : Icc t t₂ ⊆ Icc τ₂ τ₂' := (Icc_subset_Icc le_rfl ht₂.2).trans J2
  set φ : ℝ → ℝ := fun v => invFunOn ρ₂ (Icc t t₂) (ρ₁ v) with hφ
  have φp : ∀ v ∈ Icc s s₂, φ v ∈ Icc t t₂ ∧ ρ₂ (φ v) = ρ₁ v := fun v hv => by
    have h1 : ρ₁ v ∈ ρ₂ '' Icc t t₂ := by
      refine intermediate_value_Icc tt₂.le (ρ₂c.mono K2) ⟨?_, ?_⟩
      · rw [ts]
        exact ρ₁m.monotoneOn (K1 (left_mem_Icc.2 ss₂.le)) (K1 hv) hv.1
      · rw [et₂, ← es₂]
        exact ρ₁m.monotoneOn (K1 hv) (K1 (right_mem_Icc.2 ss₂.le)) hv.2
    exact ⟨invFunOn_mem h1, invFunOn_eq h1⟩
  have φs : φ s = t := by
    have h := φp s (left_mem_Icc.2 ss₂.le)
    exact ρ₂m.injOn (K2 h.1) tm (h.2.trans ts.symm)
  have φm : StrictMonoOn φ (Icc s s₂) := fun v hv w hw hvw => by
    have h1 := φp v hv
    have h2 := φp w hw
    rw [← ρ₂m.lt_iff_lt (K2 h1.1) (K2 h2.1), h1.2, h2.2]
    exact ρ₁m (K1 hv) (K1 hw) hvw
  set F : ℝ → ℝ := fun v => if v ≤ s then S v else φ v with hF
  have Fl : ∀ v, v ≤ s → F v = S v := fun v hv => ite_eq_left hv
  have Fr : ∀ v, s < v → F v = φ v := fun v hv => ite_eq_right hv.not_ge
  have Sm : StrictMonoOn S (Iic s) := fun v hv w hw hvw => by
    rw [Sv v hv, Sv w hw]
    exact σ.strictMono (show (⟨v, hv⟩ : Iic s) < ⟨w, hw⟩ from hvw)
  have Sle : ∀ v, v ≤ s → S v ≤ t := fun v hv => (Sv v hv).le.trans (σ ⟨v, hv⟩).2
  have φgt : ∀ v ∈ Ioc s s₂, t < φ v := fun v hv => by
    have := φm (left_mem_Icc.2 ss₂.le) (Ioc_subset_Icc_self hv) hv.1
    rwa [φs] at this
  have Fm : StrictMonoOn F (Iic s₂) := fun v hv w hw hvw => by
    by_cases hws : w ≤ s
    · rw [Fl v (hvw.le.trans hws), Fl w hws]
      exact Sm (hvw.le.trans hws) hws hvw
    have hws' := not_le.1 hws
    by_cases hvs : v ≤ s
    · rw [Fl v hvs, Fr w hws']
      exact (Sle v hvs).trans_lt (φgt w ⟨hws', hw⟩)
    · have hvs' := not_le.1 hvs
      rw [Fr v hvs', Fr w hws']
      exact φm ⟨hvs'.le, hv⟩ ⟨hws'.le, hw⟩ hvw
  have Fim : F '' Iic s₂ = Iic t₂ := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, hv, rfl⟩
      by_cases hvs : v ≤ s
      · rw [Fl v hvs]
        exact (Sle v hvs).trans tt₂.le
      · rw [Fr v (not_le.1 hvs)]
        exact (φp v ⟨(not_le.1 hvs).le, hv⟩).1.2
    · rcases le_or_gt w t with h | h
      · set v := σ.symm ⟨w, h⟩ with hv
        have hvs : (v : ℝ) ≤ s := v.2
        refine ⟨v, hvs.trans ss₂.le, ?_⟩
        rw [Fl _ hvs, Sv _ hvs]
        show (σ v : ℝ) = w
        rw [hv, OrderIso.apply_symm_apply]
      · have wm : w ∈ Icc t t₂ := ⟨h.le, hw⟩
        have h1 : ρ₂ w ∈ ρ₁ '' Icc s s₂ := by
          refine intermediate_value_Icc ss₂.le (ρ₁c.mono K1) ⟨?_, ?_⟩
          · rw [← ts]
            exact ρ₂m.monotoneOn tm (K2 wm) h.le
          · rw [es₂, ← et₂]
            exact ρ₂m.monotoneOn (K2 wm) (K2 (right_mem_Icc.2 tt₂.le)) hw
        obtain ⟨v, hv, e⟩ := h1
        have vs : s < v := lt_of_le_of_ne hv.1 fun hh => by
          rw [← hh, ← ts] at e
          exact h.ne (ρ₂m.injOn tm (K2 wm) e)
        refine ⟨v, hv.2, ?_⟩
        rw [Fr v vs]
        have h2 := φp v hv
        exact ρ₂m.injOn (K2 h2.1) (K2 wm) (h2.2.trans e)
  refine ⟨s₂, ss₂, t₂, tt₂, (Fm.orderIso F (Iic s₂)).trans (OrderIso.setCongr _ _ Fim), fun r => ?_⟩
  show c₂.pos (F r) = c₁.pos r
  by_cases h : (r : ℝ) ≤ s
  · rw [Fl _ h, Sv _ h]
    exact hσ ⟨r, h⟩
  · have h' := not_le.1 h
    have hr : (r : ℝ) ∈ Icc s s₂ := ⟨h'.le, r.2⟩
    have h2 := φp _ hr
    rw [Fr _ h', ρ₂p _ (K2 h2.1), ρ₁p _ (K1 hr), h2.2]

end IGBlueprint.Lib.N34_4
