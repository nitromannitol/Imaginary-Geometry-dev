import IGBlueprint.Lib.N36_3Time
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import MoT.S08S1B
import MoT.S12E1A
import MoT.S28K1Def

/-!
# Piece 16.C3a, part C: the times of the ray and of the crossing chord, read on the two curves

`Tm F C D κ`: under `F` the point of `C` at time `t` is the point of `D` at time `κ t`. `ray_tm`: the ray of the half-plane is read on the curve which
runs along the bank; `chord_tm`: the crossing chord is read on the second curve. No measures.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Anc
open IGBlueprint.Lib.N5_3Fin (Good)

namespace MoT.S16C3A

variable {A B c : Curve} {p : Piece}

/-- The times of `C` are the times `κ` of `D`, under `F`. -/
structure Tm (F : SphereMap) (C D : Curve) (κ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn κ (Icc 0 1)
  cont : ContinuousOn κ (Icc 0 1)
  maps : MapsTo κ (Icc 0 1) (Icc 0 1)
  run : ∀ t ∈ Icc (0 : ℝ) 1, F (C.run t) = D.run (κ t)

theorem cont_of_surj {κ : ℝ → ℝ} {l r : ℝ} (h : MonotoneOn κ (Icc 0 1)) (hm : MapsTo κ (Icc 0 1) (Icc l r)) (hs : SurjOn κ (Icc 0 1) (Icc l r)) :
    ContinuousOn κ (Icc 0 1) := by
  let f : Icc (0 : ℝ) 1 → Icc l r := fun x => ⟨κ x, hm x.2⟩
  have h1 : Monotone f := fun x y hxy => h x.2 y.2 hxy
  have h2 : Function.Surjective f := fun y => by
    obtain ⟨x, hx, e⟩ := hs y.2
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp (h1.continuous_of_surjective h2))

/-- **The ray read on the curve which runs along the bank.** -/
theorem ray_tm {F : SphereMap} {s : Side} {a b : ℝ} {u : ℝ → ℝ} (h : RunsAlong F s A a b u) (h0 : F (pt 0) = A.run a) (h1 : F pole = A.run b) :
    ∃ κ, Tm F (rayCurve s) A κ ∧ κ 0 = a ∧ κ 1 = b ∧
      ∀ v ∈ Ioo (0 : ℝ) 1, ∀ x > 0, (rayCurve s).run v = realPt (s.sign * x) → κ v = u x := by
  obtain ⟨l0, l1, l2, -, um, ui, uf⟩ := h
  obtain ⟨y, my, hy⟩ := S13C0.ray_run s
  have inj : ∀ {x x' : ℝ}, realPt (s.sign * x) = realPt (s.sign * x') → x = x' := fun h =>
    mul_left_cancel₀ (Lib.N4_5G.sign_ne s) (Lib.N4_5D.realPt_inj h)
  let κ : ℝ → ℝ := fun v => if v ≤ 0 then a else if v < 1 then u (y v) else b
  have k0 : κ 0 = a := ite_eq_left le_rfl
  have k1 : κ 1 = b := by show (if (1 : ℝ) ≤ 0 then a else if (1 : ℝ) < 1 then u (y 1) else b) = b; norm_num
  have k : ∀ v ∈ Ioo (0 : ℝ) 1, κ v = u (y v) := fun v hv => by
    show (if v ≤ 0 then a else if v < 1 then u (y v) else b) = _
    rw [ite_eq_right (not_le.2 hv.1), ite_eq_left hv.2]
  have km : ∀ v ∈ Ioo (0 : ℝ) 1, κ v ∈ Ioo a b := fun v hv => by rw [k v hv, ← ui]; exact mem_image_of_mem _ (hy v hv).1
  have mono : StrictMonoOn κ (Icc 0 1) := fun v hv w hw hvw => by
    rcases hv.1.eq_or_lt with rfl | hv0 <;> rcases hw.2.eq_or_lt with rfl | hw1
    · rw [k0, k1]; exact l1
    · rw [k0]; exact (km w ⟨hvw, hw1⟩).1
    · rw [k1]; exact (km v ⟨hv0, hvw⟩).2
    · have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0, hvw.trans hw1⟩
      have hw' : w ∈ Ioo (0 : ℝ) 1 := ⟨hv0.trans hvw, hw1⟩
      rw [k v hv', k w hw']; exact um (hy v hv').1 (hy w hw').1 (my hv' hw' hvw)
  have maps : MapsTo κ (Icc 0 1) (Icc a b) := fun v hv => by
    rcases hv.1.eq_or_lt with rfl | hv0
    · rw [k0]; exact ⟨le_rfl, l1.le⟩
    rcases hv.2.eq_or_lt with rfl | hv1
    · rw [k1]; exact ⟨l1.le, le_rfl⟩
    · exact Ioo_subset_Icc_self (km v ⟨hv0, hv1⟩)
  have key : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ x > 0, (rayCurve s).run v = realPt (s.sign * x) → κ v = u x := fun v hv x _ e => by
    rw [k v hv, inj ((hy v hv).2.symm.trans e)]
  have surj : SurjOn κ (Icc 0 1) (Icc a b) := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h2
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, k0⟩
    rcases ht.2.eq_or_lt with rfl | h3
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, k1⟩
    obtain ⟨x, hx, rfl⟩ : t ∈ u '' Ioi 0 := ui ▸ ⟨h2, h3⟩
    have h4 : realPt (s.sign * x) ∈ s.physicalRay := ⟨_, by
      show 0 < s.sign * (s.sign * x)
      have : s.sign * s.sign = 1 := by cases s <;> simp [Side.sign]
      rw [← mul_assoc, this, one_mul]; exact hx, rfl⟩
    rw [← S12E1.ray_open s] at h4
    obtain ⟨v, hv, e⟩ := h4
    exact ⟨v, Ioo_subset_Icc_self hv, key v hv x hx e⟩
  refine ⟨κ, ⟨mono, cont_of_surj mono.monotoneOn maps surj, fun v hv => ⟨l0.trans (maps hv).1, (maps hv).2.trans l2⟩, fun v hv => ?_⟩, k0, k1, key⟩
  rcases hv.1.eq_or_lt with rfl | hv0
  · rw [k0, S12E1.ray_zero, h0]
  rcases hv.2.eq_or_lt with rfl | hv1
  · rw [k1, S12E1.ray_one, h1]
  · rw [(hy v ⟨hv0, hv1⟩).2, k v ⟨hv0, hv1⟩]; exact uf _ (hy v ⟨hv0, hv1⟩).1

/-- A chord which stays on the real line during an interval of time covers an interval of a ray. -/
theorem real_run (hc : Good c) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) (h : ∀ t ∈ Ioo a b, c.run t ∉ half) :
    ∃ (s : Side) (x₁ x₂ : ℝ), 0 ≤ x₁ ∧ x₁ < x₂ ∧ ∀ x ∈ Ioo x₁ x₂, ∃ t ∈ Ioo a b, c.run t = realPt (s.sign * x) := by
  have hI : ∀ {t}, t ∈ Ioo a b → t ∈ Icc (0 : ℝ) 1 := fun ht => ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩
  have hp : ∀ t ∈ Ioo a b, c.run t ≠ pole := fun t ht e =>
    absurd (hc.1 (hI ht) (by simp : (1 : ℝ) ∈ unitInterval) (e.trans hc.2.2.1.symm)) (ht.2.trans_le hb).ne
  let r : ℝ → ℝ := fun t => (value (c.run t)).re
  have hr : ∀ t ∈ Ioo a b, c.run t = realPt (r t) := fun t ht => by
    rcases Lib.N5_3Fin.closed_half_cases (hc.2.2.2 ⟨t, hI ht, rfl⟩) with e | ⟨z, hz, e⟩
    · exact absurd e (hp t ht)
    · have h0 : z.im = 0 := le_antisymm (not_lt.1 fun h1 => h t ht (e ▸ ⟨z, h1, rfl⟩)) hz
      show _ = pt ((value (c.run t)).re : ℂ)
      rw [e]; exact congrArg pt (Complex.ext rfl (by simpa using h0))
  obtain ⟨t₁, h1⟩ := nonempty_Ioo.2 hab
  obtain ⟨t₂, h2⟩ := nonempty_Ioo.2 h1.2
  have h2' : t₂ ∈ Ioo a b := ⟨h1.1.trans h2.1, h2.2⟩
  have hsub : uIcc t₁ t₂ ⊆ Ioo a b := by
    rw [uIcc_of_le h2.1.le]; exact fun t ht => ⟨h1.1.trans_le ht.1, ht.2.trans_lt h2.2⟩
  have hrc : ContinuousOn r (uIcc t₁ t₂) := Complex.continuous_re.comp_continuousOn
    ((S08S1.continuousOn_value (A := {pole}ᶜ) (by simp)).comp (Lib.N17_2Window.continuous_run c).continuousOn fun t ht => hp t (hsub ht))
  have hne : r t₁ ≠ r t₂ := fun e => h2.1.ne (hc.1 (hI h1) (hI h2') (by rw [hr _ h1, hr _ h2', e]))
  have hiv := intermediate_value_uIcc hrc
  have get : ∀ v ∈ uIcc (r t₁) (r t₂), ∃ t ∈ Ioo a b, c.run t = realPt v := fun v hv => by
    obtain ⟨t, ht, rfl⟩ := hiv hv
    exact ⟨t, hsub ht, hr t (hsub ht)⟩
  have hlt : min (r t₁) (r t₂) < max (r t₁) (r t₂) := min_lt_max.2 hne
  rcases lt_or_ge 0 (max (r t₁) (r t₂)) with hM | hM
  · refine ⟨.right, max (min (r t₁) (r t₂)) 0, max (r t₁) (r t₂), le_max_right _ _, max_lt hlt hM, fun x hx => ?_⟩
    obtain ⟨t, ht, e⟩ := get x ⟨((le_max_left _ _).trans_lt hx.1).le, hx.2.le⟩
    exact ⟨t, ht, by rw [e]; simp [Side.sign]⟩
  · refine ⟨.left, -max (r t₁) (r t₂), -min (r t₁) (r t₂), by linarith, by linarith, fun x hx => ?_⟩
    obtain ⟨t, ht, e⟩ := get (-x) ⟨by show min _ _ ≤ _; linarith [hx.2], by show _ ≤ max _ _; linarith [hx.1]⟩
    exact ⟨t, ht, by rw [e]; simp [Side.sign]⟩

/-- The chart takes the points of the closed half-plane which are not in it to the curve. -/
theorem chart_out {K : Region} {A : Side → Curve} (hp : IsPiece K A p) {z : Sph} (hz : z ∈ closure half) (hn : z ∉ half) :
    p.F z ∈ (A .left).trace ∪ (A .right).trace := by
  have mem : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, (A s).run t ∈ (A .left).trace ∪ (A .right).trace := fun s t ht => by
    cases s
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr ⟨t, ht, rfl⟩
  have ends : ∀ s, p.a s ∈ Icc (0 : ℝ) 1 ∧ p.b s ∈ Icc (0 : ℝ) 1 := fun s => by
    obtain ⟨-, l0, l1, l2, -⟩ := hp.2 s
    exact ⟨⟨l0, l1.le.trans l2⟩, ⟨l0.trans l1.le, l2⟩⟩
  rcases Lib.N5_3Fin.closed_half_cases hz with rfl | ⟨w, hw, rfl⟩
  · rw [(hp.2 .left).1.2.2]; exact mem _ _ (ends _).2
  have h0 : w.im = 0 := le_antisymm (not_lt.1 fun h1 => hn ⟨w, h1, rfl⟩) hw
  have key : ∀ (s : Side) (x : ℝ), 0 < x → p.F (realPt (s.sign * x)) ∈ (A .left).trace ∪ (A .right).trace := fun s x hx => by
    obtain ⟨-, l0, -, l2, -, -, ui, uf⟩ := hp.2 s
    have h1 : p.u s x ∈ Ioo (p.a s) (p.b s) := ui ▸ mem_image_of_mem _ hx
    rw [uf x hx]; exact mem _ _ ⟨l0.trans h1.1.le, h1.2.le.trans l2⟩
  have e : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h0)
  rcases lt_trichotomy w.re 0 with h | h | h
  · have := key .left (-w.re) (by linarith)
    rw [e]; simpa [Side.sign, realPt] using this
  · rw [e, h]
    have : p.F (pt 0) ∈ _ := (hp.2 .left).1.2.1 ▸ mem _ _ (ends _).1
    simpa using this
  · have := key .right w.re h
    rw [e]; simpa [Side.sign, realPt] using this

/-- Along the chord the chart is constant on no interval of time. -/
theorem not_const {K : Region} (hA : S13C0.OnceDense A) (hp : IsPiece K (fun _ => A) p) (hc : Good c) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ x ∈ Icc a b, p.F (c.run x) ≠ p.F (c.run a) := by
  by_contra! hcon
  have hI : ∀ {t}, t ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 := fun ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hcl : ∀ {t}, t ∈ Icc a b → c.run t ∈ closure half := fun ht => hc.2.2.2 ⟨_, hI ht, rfl⟩
  have hU : ∀ z ∈ p.U, z ∉ A.trace := fun z hz h => by
    obtain ⟨w, -, e⟩ := hp.1
    exact (connectedComponentIn_subset _ _ (e ▸ hz)).2 (Or.inl h)
  have hbij := (hp.2 .left).1.1.1.2.2.1
  by_cases h : ∃ x ∈ Icc a b, c.run x ∈ half
  · obtain ⟨x, hx, hxh⟩ := h
    have all : ∀ t ∈ Icc a b, c.run t ∈ half := fun t ht => by
      by_contra hn
      have h1 : p.F (c.run t) ∈ A.trace := by simpa using chart_out hp (hcl ht) hn
      rw [hcon t ht, ← hcon x hx] at h1
      exact hU _ (hbij.mapsTo hxh) h1
    have hb' : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
    have ha' : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    exact hab.ne' (hc.1 (hI hb') (hI ha') (hbij.injOn (all b hb') (all a ha') (hcon b hb')))
  · push Not at h
    obtain ⟨s, x₁, x₂, h0, h1, h2⟩ := real_run hc ha hab hb fun t ht => h t (Ioo_subset_Icc_self ht)
    obtain ⟨-, l0, -, l2, -, um, ui, uf⟩ := hp.2 s
    have hx : ∀ x ∈ Ioo x₁ x₂, A.run (p.u s x) = p.F (c.run a) := fun x hx => by
      obtain ⟨t, ht, e⟩ := h2 x hx
      rw [← uf x (h0.trans_lt hx.1), ← e]; exact hcon t (Ioo_subset_Icc_self ht)
    obtain ⟨y₁, m1⟩ := nonempty_Ioo.2 h1
    obtain ⟨y₂, m2⟩ := nonempty_Ioo.2 m1.2
    have m2' : y₂ ∈ Ioo x₁ x₂ := ⟨m1.1.trans m2.1, m2.2⟩
    have p1 : 0 < y₁ := h0.trans_lt m1.1
    have p2 : 0 < y₂ := p1.trans m2.1
    have i1 : p.u s y₁ ∈ Ioo (p.a s) (p.b s) := ui ▸ mem_image_of_mem _ p1
    have i2 : p.u s y₂ ∈ Ioo (p.a s) (p.b s) := ui ▸ mem_image_of_mem _ p2
    obtain ⟨t, ht, hu⟩ := hA _ _ (l0.trans i1.1.le) (um p1 p2 m2.1) (i2.2.le.trans l2)
    obtain ⟨x, hx0, rfl⟩ : t ∈ p.u s '' Ioi 0 := ui ▸ ⟨i1.1.trans ht.1, ht.2.trans i2.2⟩
    have hx' : x ∈ Ioo x₁ x₂ := ⟨m1.1.trans ((um.lt_iff_lt p1 hx0).1 ht.1), ((um.lt_iff_lt hx0 p2).1 ht.2).trans m2'.2⟩
    exact ht.1.ne (hu _ ⟨l0.trans i1.1.le, i1.2.le.trans l2⟩ ((hx _ m1).trans (hx _ hx').symm))

/-- **The crossing chord read on the second curve.** -/
theorem chord_tm {K : Region} (hA : S13C0.OnceDense A) (hB : S13C0.OnceDense B) (hp : IsPiece K (fun _ => A) p) (hc : Good c)
    (hx : S28K1.IsCrossing p B c) : ∃ θ, Tm p.F c B θ := by
  have hF1 : ContinuousOn (p.F ∘ c.run) unitInterval := (hp.2 .left).1.1.2.comp (Lib.N17_2Window.continuous_run c).continuousOn
    fun t ht => hc.2.2.2 ⟨t, ht, rfl⟩
  obtain ⟨E₁, m1, -, -, -, r1⟩ := Lib.N36_3.exists_clock hF1 fun a b ha hab hb => not_const hA hp hc ha hab hb
  set α := B.firstIn p.U with hα
  set β := B.lastIn p.U with hβ
  have hIn : B.inRegion p.U ⊆ Icc 0 1 := fun t ht => ht.1
  have hαβ : α ∈ Icc (0 : ℝ) 1 ∧ β ∈ Icc (0 : ℝ) 1 ∧ α ≤ β := by
    rcases (B.inRegion p.U).eq_empty_or_nonempty with e | ⟨t, ht⟩
    · have e1 : α = 0 := by rw [hα, Curve.firstIn, e, Real.sInf_empty]
      have e2 : β = 0 := by rw [hβ, Curve.lastIn, e, Real.sSup_empty]
      rw [e1, e2]; simp
    · have b1 : BddBelow (B.inRegion p.U) := ⟨0, fun t ht => (hIn ht).1⟩
      have b2 : BddAbove (B.inRegion p.U) := ⟨1, fun t ht => (hIn ht).2⟩
      have h1 : α ≤ t := csInf_le b1 ht
      have h2 : t ≤ β := le_csSup b2 ht
      exact ⟨⟨le_csInf ⟨t, ht⟩ fun t ht => (hIn ht).1, h1.trans (hIn ht).2⟩, ⟨(hIn ht).1.trans h2, csSup_le ⟨t, ht⟩ fun t ht => (hIn ht).2⟩, h1.trans h2⟩
  have hX : Curve.ofFun (p.F ∘ c.run) = Curve.ofFun fun s => B.run (α + (β - α) * s) := hx.2
  have hF2 : ContinuousOn (fun s => B.run (α + (β - α) * s)) unitInterval :=
    ((Lib.N17_2Window.continuous_run B).comp (by fun_prop)).continuousOn
  have hlt : α < β := by
    refine lt_of_le_of_ne hαβ.2.2 fun e => ?_
    obtain ⟨φ, hφ⟩ := Lib.N17_3Fin.clocked_fun hF2
    obtain ⟨x, hx1, hx2⟩ := not_const hA hp hc le_rfl one_pos le_rfl
    have h1 : ∀ v ∈ Icc (0 : ℝ) 1, (Curve.ofFun (p.F ∘ c.run)).run v = B.run α := fun v hv => by
      obtain ⟨s, hs, rfl⟩ := hφ.surj hv
      rw [hX, hφ.run s hs, ← e, sub_self, zero_mul, add_zero]
    have h2 : ∀ t ∈ Icc (0 : ℝ) 1, p.F (c.run t) = B.run α := fun t ht => by
      rw [← h1 _ (E₁ ⟨t, ht⟩).2]; exact (r1 ⟨t, ht⟩).symm
    exact hx2 ((h2 x hx1).trans (h2 0 (by simp)).symm)
  obtain ⟨E₂, -, m2, -, -, r2⟩ := Lib.N36_3.exists_clock hF2 fun a b ha hab hb => by
    have g : ∀ x ∈ Icc (0 : ℝ) 1, α + (β - α) * x ∈ Icc (0 : ℝ) 1 := fun x hx => by
      constructor
      · nlinarith [hαβ.1.1, hx.1]
      · nlinarith [hαβ.2.1.2, hx.2]
    obtain ⟨t, ht, hu⟩ := hB (α + (β - α) * a) (α + (β - α) * b) (g a ⟨ha, hab.le.trans hb⟩).1 (by nlinarith) (g b ⟨ha.trans hab.le, hb⟩).2
    have hd : 0 < β - α := sub_pos.2 hlt
    have e : α + (β - α) * ((t - α) / (β - α)) = t := by field_simp; ring
    refine ⟨(t - α) / (β - α), ⟨by rw [le_div_iff₀ hd]; nlinarith [ht.1], by rw [div_le_iff₀ hd]; nlinarith [ht.2]⟩, fun h => ?_⟩
    simp only [e] at h
    exact ht.1.ne (hu _ (g a ⟨ha, hab.le.trans hb⟩) h.symm)
  have hd : 0 < β - α := sub_pos.2 hlt
  refine ⟨fun t => α + (β - α) * (E₂.symm (E₁ (projIcc 0 1 zero_le_one t)) : ℝ), fun t ht t' ht' htt => ?_, ?_, fun t _ => ?_, fun t ht => ?_⟩
  · have h1 : projIcc 0 1 zero_le_one t < projIcc 0 1 zero_le_one t' := by
      rw [projIcc_of_mem _ ht, projIcc_of_mem _ ht']; exact htt
    have h2 : (E₂.symm (E₁ (projIcc 0 1 zero_le_one t)) : ℝ) < E₂.symm (E₁ (projIcc 0 1 zero_le_one t')) := m2 (m1 h1)
    show α + (β - α) * _ < α + (β - α) * _
    nlinarith
  · exact (continuous_const.add (continuous_const.mul
      (continuous_subtype_val.comp (E₂.symm.continuous.comp (E₁.continuous.comp continuous_projIcc))))).continuousOn
  · have h1 := (E₂.symm (E₁ (projIcc 0 1 zero_le_one t))).2
    constructor
    · nlinarith [hαβ.1.1, h1.1]
    · nlinarith [hαβ.2.1.2, h1.2]
  · rw [projIcc_of_mem _ ht]
    have h1 := r2 (E₂.symm (E₁ ⟨t, ht⟩))
    rw [E₂.apply_symm_apply, ← hX] at h1
    exact (r1 ⟨t, ht⟩).symm.trans h1

end MoT.S16C3A
