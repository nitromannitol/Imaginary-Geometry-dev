import IGBlueprint.Lib.N78_MyfArc
import IGBlueprint.Lib.N78_MyfPsi
import IGBlueprint.Lib.N78_MxsLow

/-!
# Node 78.1, `HeldSideStep`: the side of the held path lies on one ray of the chamber

`plc`: the place in the chart of a region of the point `g z`. `one_ray`: where the places of a segment lie on the ray `e'`, the shift of the reading is that of
the lift on this ray. `seat_zero`: the place of 0 is an inner point of the ray, since the times are monotone in the segment and on the ray.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N78_Myf

open IGBlueprint IGBlueprint.E3 IGBlueprint.Lib.N78_Mue
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N79_1RulHld (Arm pt_emb)
open IGBlueprint.Lib.N79_1Cross (ext)
open IGBlueprint.Lib.N79_1Rul (rail)
open IGBlueprint.Lib.N79_1Rul.Rai (copy rail_eq)

variable {I : AnnularCut} {X : DirectedPair} {D : Chamber} {r : ℝ}

/-- The place of the point `g z` in the chart of `D`. -/
def plc (D : Chamber) (g : ℂ → ℂ) (z : ℂ) : Sph := InverseOn D.chart (closure half) (pt (g z))

theorem plc_facts (hD : D.marked) {g : ℂ → ℂ} (gc : ContinuousOn g (closure (halfDisk r))) (gi : InjOn g (closure (halfDisk r)))
    (gU : ∀ z ∈ halfDisk r, pt (g z) ∈ D.U) :
    (∀ z ∈ closure (halfDisk r), plc D g z ∈ closure half ∧ D.chart (plc D g z) = pt (g z)) ∧ ContinuousOn (plc D g) (closure (halfDisk r)) ∧
      InjOn (plc D g) (closure (halfDisk r)) := by
  have pc : ContinuousOn (fun z => pt (g z)) (closure (halfDisk r)) := OnePoint.continuous_coe.comp_continuousOn gc
  have cl : MapsTo (fun z => pt (g z)) (closure (halfDisk r)) (closure D.U) := fun z hz =>
    closure_mono (by rintro _ ⟨w, hw, rfl⟩; exact gU w hw) (pc.image_closure ⟨z, hz, rfl⟩)
  have hc : ContinuousOn (InverseOn D.chart (closure half)) (closure D.U) := by
    rw [← N79_1RulWtr.chart_onto hD]
    exact N14_1.continuousOn_inverseOn N79_1Rul.isCompact_half (N79_1Rul.chart_cont hD) (N79_1Rul.chart_inj hD)
  have h1 : ∀ z ∈ closure (halfDisk r), plc D g z ∈ closure half ∧ D.chart (plc D g z) = pt (g z) := fun z hz => by
    obtain ⟨q, hq, e1, e2, -⟩ := N78_Mhd.place hD (cl hz)
    have e : plc D g z = q := e2
    rw [e]; exact ⟨hq, e1⟩
  exact ⟨h1, hc.comp pc cl, fun z hz w hw e => gi hz hw (pt_emb.injective (by rw [← (h1 z hz).2, ← (h1 w hw).2, e]))⟩

theorem ray_ne {e : Side} {ξ : ℝ} (h : ξ ∈ e.ray) : ξ ≠ 0 := fun h0 => by
  rw [h0] at h; exact absurd h (by show ¬ 0 < e.sign * 0; simp)

theorem ray_abs' {e : Side} {ξ η : ℝ} (h : ξ ∈ e.ray) (h' : η ∈ e.ray) (hab : |ξ| = |η|) : ξ = η := by
  rcases abs_eq_abs.1 hab with h1 | h1
  · exact h1
  · have a : 0 < e.sign * ξ := h
    have b : 0 < e.sign * η := h'
    rw [h1] at a; linarith

theorem seat_mono (hr : 0 < r) {q : ℝ → Sph} (qc : ContinuousOn q (Icc (-r) r)) (qi : InjOn q (Icc (-r) r)) {e : Side}
    (hq : ∀ x ∈ Icc (-r) r, q x = pole ∨ q x = realPt 0 ∨ ∃ ξ ∈ e.ray, q x = realPt ξ) {t : ℝ → ℝ} (ht : StrictMonoOn t (Icc (-r) r))
    (ho : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, ∀ ξ ∈ e.ray, ∀ η ∈ e.ray, q x = realPt ξ → q y = realPt η → |ξ| < |η| → t x < t y) :
    ∃ ξ ∈ e.ray, q 0 = realPt ξ := by
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  -- on every side there is a place on the ray
  have pick : ∀ a b : ℝ, a ∈ Icc (-r) r → b ∈ Icc (-r) r → a ≠ b → a ≠ 0 → b ≠ 0 → (q 0 = pole ∨ q 0 = realPt 0) →
      ∃ x, (x = a ∨ x = b) ∧ ∃ ξ ∈ e.ray, q x = realPt ξ := fun a b ha hb hab ha0 hb0 hs => by
    by_contra hno
    push Not at hno
    have h1 : q a = pole ∨ q a = realPt 0 := by
      rcases hq a ha with h | h | ⟨ξ, h, h'⟩
      exacts [Or.inl h, Or.inr h, absurd h' (hno a (Or.inl rfl) ξ h)]
    have h2 : q b = pole ∨ q b = realPt 0 := by
      rcases hq b hb with h | h | ⟨ξ, h, h'⟩
      exacts [Or.inl h, Or.inr h, absurd h' (hno b (Or.inr rfl) ξ h)]
    rcases hs with h | h <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact ha0 (qi ha h0 (h1.trans h.symm))
    · exact ha0 (qi ha h0 (h1.trans h.symm))
    · exact hb0 (qi hb h0 (h2.trans h.symm))
    · exact hab (qi ha hb (h1.trans h2.symm))
    · exact hab (qi ha hb (h1.trans h2.symm))
    · exact hb0 (qi hb h0 (h2.trans h.symm))
    · exact ha0 (qi ha h0 (h1.trans h.symm))
    · exact ha0 (qi ha h0 (h1.trans h.symm))
  have near : ∀ U : Set Sph, IsOpen U → q 0 ∈ U → ∃ δ > 0, δ ≤ r ∧ ∀ x : ℝ, |x| < δ → q x ∈ U := fun U hU hm => by
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 ((qc 0 h0) (hU.mem_nhds hm))
    refine ⟨min δ r, lt_min hδ hr, min_le_right _ _, fun x hx => hb ⟨?_, ?_⟩⟩
    · rw [mem_ball, Real.dist_eq, sub_zero]; exact hx.trans_le (min_le_left _ _)
    · exact abs_le.1 (hx.le.trans (min_le_right _ _))
  rcases hq 0 h0 with h | h | h
  · -- the place is at infinity
    exfalso
    obtain ⟨x₂, hx₂, ξ₂, hξ₂, e₂⟩ := pick (r / 2) (r / 3) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith [hr]) (by positivity)
      (by positivity) (Or.inl h)
    have hx₂' : x₂ ∈ Icc (-r) r ∧ 0 < x₂ := by rcases hx₂ with rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, by positivity⟩
    have hU : IsOpen (pt '' closedBall (0 : ℂ) |ξ₂|)ᶜ := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed.isOpen_compl
    obtain ⟨δ, hδ, hδr, hb⟩ := near _ hU (by rw [h]; rintro ⟨z, -, e'⟩; exact OnePoint.coe_ne_infty z e')
    have hx : -(δ / 2) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
    have h1 := hb (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
    have far : ∀ ξ : ℝ, q (-(δ / 2)) = realPt ξ → |ξ₂| < |ξ| := fun ξ e' => by
      by_contra h2
      exact h1 ⟨(ξ : ℂ), by simpa using not_lt.1 h2, e'.symm⟩
    rcases hq _ hx with h2 | h2 | ⟨ξ, hξ, h2⟩
    · have := qi hx h0 (h2.trans h.symm); linarith
    · have := far 0 h2; rw [abs_zero] at this; exact absurd this (abs_nonneg _).not_gt
    · have h3 := ho _ hx₂'.1 _ hx _ hξ₂ _ hξ e₂ h2 (far ξ h2)
      exact absurd h3 (ht hx hx₂'.1 (by linarith [hx₂'.2])).not_gt
  · exfalso
    obtain ⟨x₁, hx₁, ξ₁, hξ₁, e₁⟩ := pick (-(r / 2)) (-(r / 3)) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith [hr])
      (by linarith [hr]) (by linarith [hr]) (Or.inr h)
    have hx₁' : x₁ ∈ Icc (-r) r ∧ x₁ < 0 := by rcases hx₁ with rfl | rfl <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have hU : IsOpen (pt '' ball (0 : ℂ) |ξ₁|) := pt_emb.isOpenMap _ isOpen_ball
    obtain ⟨δ, hδ, hδr, hb⟩ := near _ hU (by rw [h]; exact ⟨0, mem_ball_self (abs_pos.2 (ray_ne hξ₁)), by simp [realPt]⟩)
    have hx : δ / 2 ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
    have h1 := hb (δ / 2) (by rw [abs_of_pos (by linarith)]; linarith)
    rcases hq _ hx with h2 | h2 | ⟨ξ, hξ, h2⟩
    · rw [h2] at h1; obtain ⟨z, -, e'⟩ := h1; exact OnePoint.coe_ne_infty z e'
    · have := qi hx h0 (h2.trans h.symm); linarith
    · rw [h2] at h1
      obtain ⟨z, hz, e'⟩ := h1
      have e3 : z = (ξ : ℂ) := pt_emb.injective e'
      rw [e3, mem_ball_zero_iff, Complex.norm_real] at hz
      have h3 := ho _ hx _ hx₁'.1 _ hξ _ hξ₁ h2 e₁ hz
      exact absurd h3 (ht hx₁'.1 hx (by linarith [hx₁'.2])).not_gt
  · exact h

/-- **The place of 0 is on the ray.** -/
theorem seat_zero (hr : 0 < r) {q : ℝ → Sph} (qc : ContinuousOn q (Icc (-r) r)) (qi : InjOn q (Icc (-r) r)) {e : Side}
    (hq : ∀ x ∈ Icc (-r) r, q x = pole ∨ q x = realPt 0 ∨ ∃ ξ ∈ e.ray, q x = realPt ξ) {t : ℝ → ℝ}
    (ht : StrictMonoOn t (Icc (-r) r) ∨ StrictAntiOn t (Icc (-r) r))
    (ho : ∀ x ∈ Icc (-r) r, ∀ y ∈ Icc (-r) r, ∀ ξ ∈ e.ray, ∀ η ∈ e.ray, q x = realPt ξ → q y = realPt η → |ξ| < |η| → t x < t y) :
    ∃ ξ ∈ e.ray, q 0 = realPt ξ := by
  rcases ht with ht | ht
  · exact seat_mono hr qc qi hq ht ho
  · have m : MapsTo (fun x : ℝ => -x) (Icc (-r) r) (Icc (-r) r) := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have := seat_mono (e := e) hr (q := fun x => q (-x)) (t := fun x => t (-x)) (qc.comp continuous_neg.continuousOn m)
      (fun x hx y hy e => neg_injective (qi (m hx) (m hy) e)) (fun x hx => hq _ (m hx)) (fun x hx y hy h => ht (m hy) (m hx) (neg_lt_neg h))
      fun x hx y hy => ho _ (m hx) _ (m hy)
    simpa using this

/-- **The shift is that of the ray.** -/
theorem one_ray (hI : I.marked) (o : I.ordered X) {j : Bool} (hb : NoBank (pr X j)) {second : Bool} {k : ℤ} {f : ℝ → ℂ}
    (fc : ContinuousOn f (Icc (-r) r)) (fi : InjOn f (Icc (-r) r)) (hf : ∀ x ∈ Icc (-r) r, ∃ s ∈ Ioo (0 : ℝ) 1, f x = value ((pr X j).run s))
    {q : ℝ → Sph} (qi : InjOn q (Icc (-r) r)) (hq : ∀ x ∈ Icc (-r) r, D.chart (q x) = pt (deck k (f x))) {F : Finset ℝ} {e : Side}
    (hW : ∀ ξ ∈ e.ray, ξ ∉ F → ∃ z, D.chart (realPt ξ) = pt z ∧ (z ∈ range (rail I (pr X j) second e) ∨ z.re = 0 ∨ z.re = I.modulus))
    {a b : ℝ} (hab : a < b) (hs : Icc a b ⊆ Icc (-r) r) (hray : ∀ x ∈ Icc a b, ∃ ξ ∈ e.ray, q x = realPt ξ) : k = copy second e := by
  by_contra hne
  obtain ⟨M', Y, P⟩ : ∃ M' Y, Arm (pr X j) M' I.modulus Y := by
    obtain ⟨Y₁, Y₂, R⟩ := rank_of hI o; cases j; exacts [⟨_, _, R.one⟩, ⟨_, _, R.two⟩]
  have hfe : ∀ x ∈ Icc (-r) r, ∃ s ∈ Ioo (0 : ℝ) 1, f x = ext (pr X j) s ∧ pt (f x) = (pr X j).run s := fun x hx => by
    obtain ⟨s, hs, e1⟩ := hf x hx
    have hs' := Ioo_subset_Icc_self hs
    exact ⟨s, hs, by rw [e1, Arm.ext_mid hs'], by rw [e1, ← P.run_pt hs']⟩
  set n := copy second e - k with hn
  have pn : ProperLine (deck n ∘ ext (pr X j)) := N29_2.properLine_deck P.proper n
  have Fc : IsClosed (range (deck n ∘ ext (pr X j))) := by
    obtain ⟨hU, hD, -, hcov, -⟩ := pn.sides
    rw [← isOpen_compl_iff, ← hcov]; exact hU.union hD
  have Gc : IsClosed {z : ℂ | z.re = 0} := isClosed_eq Complex.continuous_re continuous_const
  have fc' := fc.mono hs
  -- all but finitely many points
  have most : ∀ x ∈ Icc a b, q x ∉ realPt '' (F : Set ℝ) → f x ∈ range (deck n ∘ ext (pr X j)) ∨ (f x).re = 0 := fun x hx hxF => by
    obtain ⟨ξ, hξ, e1⟩ := hray x hx
    obtain ⟨z, e2, h⟩ := hW ξ hξ fun h => hxF ⟨ξ, h, e1.symm⟩
    have e3 : z = deck k (f x) := pt_emb.injective (by rw [← e2, ← e1, hq x (hs hx)])
    have er : z.re = (f x).re := by rw [e3]; simp [deck]
    obtain ⟨s, hs', e4, -⟩ := hfe x (hs hx)
    rcases h with h | h | h
    · left
      rw [rail_eq] at h
      have := dk_mem (m := -k) h
      rwa [e3, N79_1Rul.Rai.deck_neg, show -k + copy second e = n by rw [hn]; ring] at this
    · exact Or.inr (er ▸ h)
    · exact absurd (er ▸ h) (by rw [e4]; exact (P.re_lt hs'.2).ne)
  have fin : (Icc a b ∩ q ⁻¹' (realPt '' (F : Set ℝ))).Finite :=
    Set.Finite.of_finite_image ((F.finite_toSet.image _).subset (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)) (qi.mono fun _ hx => hs hx.1)
  have all : ∀ x ∈ Icc a b, f x ∈ range (deck n ∘ ext (pr X j)) ∨ (f x).re = 0 := by
    have hT : IsClosed (Icc a b ∩ f ⁻¹' (range (deck n ∘ ext (pr X j)) ∪ {z : ℂ | z.re = 0})) := fc'.preimage_isClosed_of_isClosed isClosed_Icc (Fc.union Gc)
    have h2 : Ioo a b ⊆ closure (Ioo a b ∩ (Icc a b ∩ q ⁻¹' (realPt '' (F : Set ℝ)))ᶜ) := (fin.countable.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo
    have h3 : Ioo a b ∩ (Icc a b ∩ q ⁻¹' (realPt '' (F : Set ℝ)))ᶜ ⊆ Icc a b ∩ f ⁻¹' (range (deck n ∘ ext (pr X j)) ∪ {z : ℂ | z.re = 0}) :=
      fun x hx => ⟨Ioo_subset_Icc_self hx.1, most x (Ioo_subset_Icc_self hx.1) fun h => hx.2 ⟨Ioo_subset_Icc_self hx.1, h⟩⟩
    have h4 := closure_mono (h2.trans (closure_mono h3))
    rw [closure_Ioo hab.ne, closure_closure, hT.closure_eq] at h4
    exact fun x hx => (h4 hx).2
  obtain ⟨c, d, hcd, hcs, h | h⟩ := N78_Mxs.split_arc hab fc' (G := {z : ℂ | z.re = 0}) Fc all
  · exact no_self hI o j (show n ≠ 0 from fun h => hne (by omega)) hcd (fc'.mono hcs) (fi.mono (hcs.trans hs))
      (fun x hx => by obtain ⟨s, -, e4, -⟩ := hfe x (hs (hcs hx)); exact ⟨s, e4.symm⟩) h
  · exact no_bank hb hcd (fc'.mono hcs) (fi.mono (hcs.trans hs)) h fun x hx => by
      obtain ⟨s, hs', -, e4⟩ := hfe x (hs (hcs hx)); rw [e4]; exact ⟨s, Ioo_subset_Icc_self hs', rfl⟩

end IGBlueprint.Lib.N78_Myf
