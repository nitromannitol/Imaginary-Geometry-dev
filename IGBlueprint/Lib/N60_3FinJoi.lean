import IGBlueprint.Lib.N60_3FinCrv
import IGBlueprint.Lib.N1_1Join

/-!
# Node 60.3: joins and pieces of curves given by functions

`join_fun`: the join of two curves given by functions. `along_part`: the piece of `A` along which `f` runs. `suffix`: `f` and the rest of `A`
form a tail of `A`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N60_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked ofFun_reparam ofFun_congr)

/-- `F`, then `G`. -/
def cat {α : Type} (F G : ℝ → α) (t : ℝ) : α := if t ≤ 1/2 then F (2*t) else G (2*t-1)

theorem cat_l {α : Type} (F G : ℝ → α) {t : ℝ} (h : t ≤ 1/2) : cat F G t = F (2*t) := ite_eq_left h
theorem cat_r {α : Type} (F G : ℝ → α) {t : ℝ} (h : 1/2 < t) : cat F G t = G (2*t-1) := ite_eq_right (not_le.2 h)

/-- Two monotone surjections, one after the other. -/
theorem cat_clk {φ ψ : ℝ → ℝ} {p w q : ℝ} (hpw : p ≤ w) (hwq : w ≤ q) (h1 : MonotoneOn φ (Icc 0 1)) (h2 : MapsTo φ (Icc 0 1) (Icc p w))
    (h3 : SurjOn φ (Icc 0 1) (Icc p w)) (h1' : MonotoneOn ψ (Icc 0 1)) (h2' : MapsTo ψ (Icc 0 1) (Icc w q))
    (h3' : SurjOn ψ (Icc 0 1) (Icc w q)) :
    MonotoneOn (cat φ ψ) (Icc 0 1) ∧ MapsTo (cat φ ψ) (Icc 0 1) (Icc p q) ∧ SurjOn (cat φ ψ) (Icc 0 1) (Icc p q) := by
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 1/2 → 2*t ∈ Icc (0 : ℝ) 1 := fun t ht h => ⟨by linarith [ht.1], by linarith⟩
  have hr : ∀ t ∈ Icc (0 : ℝ) 1, 1/2 < t → 2*t-1 ∈ Icc (0 : ℝ) 1 := fun t ht h => ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨fun s hs t ht hst => ?_, fun t ht => ?_, fun v hv => ?_⟩
  · rcases le_or_gt t (1/2) with h | h
    · rw [cat_l _ _ h, cat_l _ _ (hst.trans h)]; exact h1 (hl s hs (hst.trans h)) (hl t ht h) (by linarith)
    · rw [cat_r _ _ h]
      rcases le_or_gt s (1/2) with h' | h'
      · rw [cat_l _ _ h']; exact (h2 (hl s hs h')).2.trans (h2' (hr t ht h)).1
      · rw [cat_r _ _ h']; exact h1' (hr s hs h') (hr t ht h) (by linarith)
  · rcases le_or_gt t (1/2) with h | h
    · rw [cat_l _ _ h]; exact ⟨(h2 (hl t ht h)).1, (h2 (hl t ht h)).2.trans hwq⟩
    · rw [cat_r _ _ h]; exact ⟨hpw.trans (h2' (hr t ht h)).1, (h2' (hr t ht h)).2⟩
  · rcases le_or_gt v w with h | h
    · obtain ⟨r, hr', e⟩ := h3 ⟨hv.1, h⟩
      refine ⟨r/2, ⟨by linarith [hr'.1], by linarith [hr'.2]⟩, ?_⟩
      rw [cat_l _ _ (by linarith [hr'.2]), show 2*(r/2) = r by ring, e]
    · obtain ⟨r, hr', e⟩ := h3' ⟨h.le, hv.2⟩
      rcases hr'.1.eq_or_lt with h0 | h0
      · have h5 := (h2' (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)).1
        -- `ψ 0 = v > w`: impossible, because `w` is a value of the monotone `ψ`
        obtain ⟨r', hr'', e'⟩ := h3' (show w ∈ Icc w q from ⟨le_rfl, hwq⟩)
        have := h1' ⟨le_rfl, zero_le_one⟩ hr'' hr''.1
        rw [e', h0, e] at this; linarith
      · refine ⟨(r+1)/2, ⟨by linarith, by linarith [hr'.2]⟩, ?_⟩
        rw [cat_r _ _ (by linarith), show 2*((r+1)/2)-1 = r by ring, e]

theorem join_fun {F G : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hG : ContinuousOn G (Icc 0 1)) (h : F 1 = G 0) :
    (Curve.ofFun F).join (Curve.ofFun G) = Curve.ofFun (cat F G) := by
  obtain ⟨φ, hφ⟩ := exists_clocked hF
  obtain ⟨ψ, hψ⟩ := exists_clocked hG
  have hab : (Curve.ofFun F).finish = (Curve.ofFun G).start := by rw [hφ.finish, hψ.start, h]
  obtain ⟨h1, h2, h3⟩ := cat_clk (φ := fun t => φ t / 2) (ψ := fun t => (1 + ψ t)/2) (p := 0) (w := 1/2) (q := 1) (by norm_num) (by norm_num)
    (fun s hs t ht hst => by have := hφ.mono hs ht hst; simp only; linarith)
    (fun t ht => ⟨by linarith [(hφ.maps ht).1], by linarith [(hφ.maps ht).2]⟩)
    (fun v hv => by
      obtain ⟨r, hr, e⟩ := hφ.surj (show 2*v ∈ Icc (0:ℝ) 1 from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      exact ⟨r, hr, by simp only [e]; ring⟩)
    (fun s hs t ht hst => by have := hψ.mono hs ht hst; simp only; linarith)
    (fun t ht => ⟨by linarith [(hψ.maps ht).1], by linarith [(hψ.maps ht).2]⟩)
    (fun v hv => by
      obtain ⟨r, hr, e⟩ := hψ.surj (show 2*v-1 ∈ Icc (0:ℝ) 1 from ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      exact ⟨r, hr, by simp only [e]; ring⟩)
  refine (ofFun_reparam (g := cat (Curve.ofFun F).run (Curve.ofFun G).run) (N1_1J.continuous_joinF hab).continuousOn
    ⟨h1, h2, h3⟩ fun t ht => ?_).symm
  rcases le_or_gt t (1/2) with h' | h'
  · have ht' : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    rw [cat_l F G h', cat_l (fun t => φ t / 2) _ h', cat_l _ _ (by linarith [(hφ.maps ht').2]), mul_div_cancel₀ _ two_ne_zero, hφ.run _ ht']
  · have ht' : 2*t-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    rw [cat_r F G h', cat_r (fun t => φ t / 2) _ h', ← hψ.run _ ht']
    rcases (hψ.maps ht').1.eq_or_lt with h0 | h0
    · rw [← h0, cat_l _ _ (by norm_num)]
      norm_num; exact hab
    · rw [cat_r _ _ (by linarith)]; congr 1; ring

/-- The affine clock. -/
def lin (a b r : ℝ) : ℝ := a + (b - a) * r

theorem lin_mem {a b r : ℝ} (hab : a ≤ b) (hr : r ∈ Icc (0:ℝ) 1) : lin a b r ∈ Icc a b := by
  unfold lin; exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩

theorem lin_surj {a b v : ℝ} (hab : a ≤ b) (hv : v ∈ Icc a b) : ∃ r ∈ Icc (0:ℝ) 1, lin a b r = v := by
  rcases hab.eq_or_lt with h | h
  · subst h; exact ⟨0, ⟨le_rfl, zero_le_one⟩, by unfold lin; linarith [hv.1, hv.2]⟩
  · have hd : 0 < b - a := by linarith
    exact ⟨(v-a)/(b-a), ⟨div_nonneg (by linarith [hv.1]) hd.le, (div_le_one hd).2 (by linarith [hv.2])⟩, by
      unfold lin; rw [mul_div_cancel₀ _ hd.ne']; ring⟩

theorem lin_mono {a b : ℝ} (hab : a ≤ b) : Monotone (lin a b) := fun r s h => by
  unfold lin; nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 hab)]

theorem lin_cont (a b : ℝ) : Continuous (lin a b) := by unfold lin; fun_prop

theorem lin_one (a b : ℝ) : lin a b 1 = b := by unfold lin; ring
theorem lin_zero (a b : ℝ) : lin a b 0 = a := by unfold lin; ring

/-- A piece of `A` with a monotone surjective clock. -/
theorem part_clk (A : Curve) {p q : ℝ} (hpq : p < q) {F : ℝ → Sph} {κ : ℝ → ℝ} (h1 : MonotoneOn κ (Icc 0 1))
    (h2 : MapsTo κ (Icc 0 1) (Icc p q)) (h3 : SurjOn κ (Icc 0 1) (Icc p q)) (h : ∀ t ∈ Icc (0:ℝ) 1, A.run (κ t) = F t) :
    A.part p q = Curve.ofFun F := by
  have hd : 0 < q - p := by linarith
  refine (ofFun_reparam (g := fun s => A.run (p + (q-p)*s)) (φ := fun t => (κ t - p)/(q-p))
    ((N17_2Window.continuous_run A).comp (by fun_prop)).continuousOn ⟨?_, ?_, ?_⟩ fun t ht => ?_).symm
  · exact fun s hs t ht hst => div_le_div_of_nonneg_right (by linarith [h1 hs ht hst]) hd.le
  · exact fun t ht => ⟨div_nonneg (by linarith [(h2 ht).1]) hd.le, (div_le_one hd).2 (by linarith [(h2 ht).2])⟩
  · intro v hv
    obtain ⟨r, hr, e⟩ := h3 (lin_mem hpq.le hv)
    exact ⟨r, hr, by simp only [e, lin]; rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hd.ne']⟩
  · show A.run (p + (q-p)*((κ t - p)/(q-p))) = _
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, h t ht]

variable {A : Curve} {f : ℝ → Sph}

theorem along_part (hA : A.Simple) {a b : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) (h : Along A f (Icc a b)) {v w : ℝ}
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) (ev : A.run v = f a) (ew : A.run w = f b) :
    v < w ∧ A.part v w = Curve.ofFun (f ∘ lin a b) ∧ ∃ κ : ℝ → ℝ, MonotoneOn κ (Icc 0 1) ∧ MapsTo κ (Icc 0 1) (Icc v w) ∧
      SurjOn κ (Icc 0 1) (Icc v w) ∧ κ 1 = w ∧ ∀ t ∈ Icc (0:ℝ) 1, A.run (κ t) = f (lin a b t) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hvw := h.2 a ha b hb hab v hv w hw ev ew
  obtain ⟨τ, hτ, hm⟩ := h.time
  have hτc : ContinuousOn τ (Icc a b) := N60_1Fin.time_cont hA hf hτ
  have e1 : τ a = v := hA (hτ a ha).1 hv ((hτ a ha).2.trans ev.symm)
  have e2 : τ b = w := hA (hτ b hb).1 hw ((hτ b hb).2.trans ew.symm)
  have k1 : MonotoneOn (τ ∘ lin a b) (Icc 0 1) := fun s hs t ht hst =>
    hm.monotoneOn (lin_mem hab.le hs) (lin_mem hab.le ht) (lin_mono hab.le hst)
  have k2 : MapsTo (τ ∘ lin a b) (Icc 0 1) (Icc v w) := fun t ht => by
    have := lin_mem hab.le ht
    exact ⟨e1 ▸ hm.monotoneOn ha this this.1, e2 ▸ hm.monotoneOn this hb this.2⟩
  have k3 : SurjOn (τ ∘ lin a b) (Icc 0 1) (Icc v w) := fun x hx => by
    obtain ⟨y, hy, e⟩ := intermediate_value_Icc hab.le hτc (by rwa [e1, e2])
    obtain ⟨r, hr, e'⟩ := lin_surj hab.le hy
    exact ⟨r, hr, by rw [Function.comp, e', e]⟩
  have k4 : ∀ t ∈ Icc (0:ℝ) 1, A.run ((τ ∘ lin a b) t) = f (lin a b t) := fun t ht => (hτ _ (lin_mem hab.le ht)).2
  exact ⟨hvw, part_clk A hvw k1 k2 k3 k4, _, k1, k2, k3, by rw [Function.comp, lin_one, e2], k4⟩

/-- **`f` and the rest of `A` form a tail of `A`.** -/
theorem suffix (hA : A.Simple) {a : ℝ} (ha : a < 1) (hf : ContinuousOn f (Icc a 1)) (h : Along A f (Icc a 1)) {w : ℝ}
    (hw : w ∈ Icc (0:ℝ) 1) (ew : A.run w = f 1) : ((Curve.ofFun (f ∘ lin a 1)).join (A.part w 1)).suffixOf A := by
  obtain ⟨v, hv, ev⟩ := h.1 a ⟨le_rfl, ha.le⟩
  obtain ⟨hvw, -, κ, k1, k2, k3, -, k5⟩ := along_part hA ha hf h hv hw ev ew
  refine ⟨v, hv, ?_⟩
  obtain ⟨c1, c2, c3⟩ := cat_clk (ψ := lin w 1) hvw.le hw.2 k1 k2 k3 ((lin_mono hw.2).monotoneOn _) (fun t ht => lin_mem hw.2 ht)
    (fun x hx => lin_surj hw.2 hx)
  have h1 := join_fun (F := f ∘ lin a 1) (G := fun s => A.run (lin w 1 s))
    (hf.comp (lin_cont a 1).continuousOn fun t ht => lin_mem ha.le ht) ((N17_2Window.continuous_run A).comp (lin_cont w 1)).continuousOn
    (by simp only [Function.comp, lin_one, lin_zero, ew])
  refine (part_clk A (hvw.trans_le hw.2) c1 c2 c3 fun t ht => ?_).trans h1.symm
  rcases le_or_gt t (1/2) with h' | h'
  · rw [cat_l _ _ h', cat_l _ _ h', k5 _ ⟨by linarith [ht.1], by linarith⟩]; rfl
  · rw [cat_r _ _ h', cat_r _ _ h']

end IGBlueprint.Lib.N60_3Fin
