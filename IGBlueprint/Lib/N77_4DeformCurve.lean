import IGBlueprint.Lib.N77_4DeformStep
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N1_2Restart
import IGBlueprint.Lib.N29_7FinRun
import IGBlueprint.Lib.N5_2
import IGBlueprint.Lib.N17_2Window
import IGBlueprint.Lib.N17_2Moves
import IGBlueprint.Lib.CurveBorel
import IGBlueprint.Lib.CurveMeasCore

/-! Node 77.4: the deformation step on curves. A crossing pair of curves gives the two walls
(`walls_of_xing`), walls give back a crossing pair (`xing_of_walls`), and `deform_xing` is the
first clause of `deformation`: a nearby first curve, and then a nearby second curve, lower the
largest number of lines through one point. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric
open IGBlueprint.Lib.N29_1

namespace IGBlueprint.Lib.N77_4

open IGBlueprint
open IGBlueprint.Lib.N29_7Fin (Clock)

/-- The planar path of a curve. -/
def uc (X : Curve) : ℝ → ℂ := fun t => value (X.run t)

theorem run_eq_pt {X : Curve} (h : pole ∉ X.trace) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    X.run t = pt (uc X t) := by
  have hp : X.run t ≠ pole := fun e => h ⟨t, ht, e⟩
  unfold uc
  induction hx : X.run t using OnePoint.rec with
  | infty => exact absurd hx hp
  | coe z => rfl

theorem continuousOn_uc {X : Curve} (h : pole ∉ X.trace) : ContinuousOn (uc X) (Icc 0 1) := by
  have hpt : Topology.IsEmbedding (fun z : ℂ => (z : Sph)) := OnePoint.isOpenEmbedding_coe.isEmbedding
  rw [hpt.isInducing.continuousOn_iff]
  exact (N17_2Window.continuous_run X).continuousOn.congr fun t ht => (run_eq_pt h ht).symm

theorem cross_uc {X : Curve} {m h : ℝ} (hm : 0 < m) (hX : X.Simple) (hp : pole ∉ X.trace)
    (h0 : X.start = pt ((h:ℂ)*I)) (h1 : X.finish ∈ pt '' {z : ℂ | z.re = m})
    (ht : X.trace ⊆ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m})) : Cross m h (uc X) where
  cont := continuousOn_uc hp
  inj := fun s hs t ht' e => hX hs ht' (by rw [run_eq_pt hp hs, run_eq_pt hp ht', e])
  zero := by
    show value X.start = _
    rw [h0]
    rfl
  re := fun t ht' => by
    have h2 : (uc X t : Sph) ∈ closure ((fun z : ℂ => (z : Sph)) '' {z : ℂ | z.re ∈ Ioo 0 m}) := by
      have : X.run t ∈ closure (pt '' {z : ℂ | z.re ∈ Ioo 0 m}) := ht ⟨t, ht', rfl⟩
      rw [run_eq_pt hp ht'] at this
      exact this
    have h3 : uc X t ∈ closure {z : ℂ | z.re ∈ Ioo 0 m} := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.closure_eq_preimage_closure_image]
      exact h2
    have e : {z : ℂ | z.re ∈ Ioo 0 m} = re ⁻¹' Ioo 0 m := rfl
    rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne] at h3
    exact h3
  one := by
    obtain ⟨z, hz, e⟩ := h1
    have : uc X 1 = z := by
      show value X.finish = z
      rw [← e]
      rfl
    rw [this]
    exact hz

/-- The first clauses of a crossing pair (all but the places of landing). -/
def Ordered (F : Frame) (A : Curve × Curve) : Prop :=
  let a := F.extendedLine A.1
  let b := F.extendedLine A.2
  (∀ s : Bool, let B := if s then A.2 else A.1
    B.Simple ∧ B.start = F.start s ∧ B.finish ∈ F.oneEdge ∧
      B.trace ⊆ closure F.strip ∧ B.firstTime F.oneEdge = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (F.start e))) ∉ B.openTrace) ∧
  Disjoint (A.1.trace \ {A.1.start})
    (pt '' (fun y : ℝ => y*Complex.I) '' Icc (F.force-fullTurn) F.force) ∧
  (∀ j : ℤ, let C := ptr a j
             let D := ptr b j
             plower C D ∧ plower D (ptr a (j+1)) ∧
               ¬ C.sharedAny D ∧ ¬ D.sharedAny (ptr a (j+1)))

/-- A crossing pair with the receivers `R`. -/
def Xing (F : Frame) (R : Bool → Set Sph) (A : Curve × Curve) : Prop :=
  Ordered F A ∧ A.1.finish ∈ R false ∧ A.2.finish ∈ R true

theorem deck_eq (j : ℤ) (w : ℂ) : deck j w = w + turn j := by
  unfold deck turn
  push_cast
  ring

theorem turn_zero' : turn 0 = 0 := by simp [turn]

theorem pos_eq (F : Frame) (X : Curve) : (F.extendedLine X).pos = extPath (uc X) := by
  funext t
  show (if t < 0 then value X.start+t else if t ≤ 1 then value (X.run t)
    else value X.finish+((t-1 : ℝ) : ℂ)) = extPath (uc X) t
  split_ifs with h0 h1
  · rw [extPath_left _ h0.le]
    rfl
  · rw [extPath_mid _ ⟨not_lt.1 h0, h1⟩]
    rfl
  · rw [extPath_right _ (not_le.1 h1).le]
    first
      | rfl
      | (push_cast; rfl)
      | simp [uc, Curve.finish]

theorem pos_ptr (F : Frame) (X : Curve) (j : ℤ) :
    (ptr (F.extendedLine X) j).pos = fun t => extPath (uc X) t + turn j := by
  funext t
  show deck j ((F.extendedLine X).pos t) = _
  rw [pos_eq, deck_eq]

theorem shares_of_sharedAny {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (h : a.sharedAny b) : Shares a.pos b.pos := by
  obtain ⟨s, -, u, -, t, -, v, -, hsu, -, e⟩ := h
  refine ⟨s, u, hsu, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have c : ∀ (c : Passage), ProperLine c.pos → ∀ s u : ℝ,
      ContinuousOn (fun r => pt (c.pos (s+(u-s)*r))) unitInterval := fun c hc s u =>
    (OnePoint.continuous_coe.comp (hc.cont.comp (by fun_prop))).continuousOn
  have hr : (x-s)/(u-s) ∈ unitInterval :=
    ⟨div_nonneg (by linarith [hx.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hx.2])⟩
  have : pt (a.pos x) ∈ (a.piece s u).trace := by
    unfold Passage.piece
    rw [N5_2.trace_ofFun (c a ha s u)]
    refine ⟨_, hr, ?_⟩
    show pt (a.pos (s+(u-s)*((x-s)/(u-s)))) = _
    rw [mul_div_cancel₀ _ (sub_pos.2 hsu).ne', add_sub_cancel]
  rw [e] at this
  unfold Passage.piece at this
  rw [N5_2.trace_ofFun (c b hb t v)] at this
  obtain ⟨r, -, hr'⟩ := this
  exact ⟨_, OnePoint.coe_injective hr'⟩

theorem ofFun_clock {F G : ℝ → Sph} {φ : ℝ → ℝ} (hG : ContinuousOn G (Icc 0 1)) (hφ : Clock φ)
    (h : ∀ r ∈ Icc (0:ℝ) 1, F r = G (φ r)) : Curve.ofFun F = Curve.ofFun G := by
  let ψ : unitInterval → unitInterval := fun r => ⟨φ r, hφ.maps r.2⟩
  have hψc : Continuous ψ := (continuousOn_iff_continuous_domRestrict.1 hφ.cont).subtype_mk _
  have hψm : Monotone ψ := fun r r' hr => hφ.mono.monotoneOn r.2 r'.2 hr
  let q : RawCurve := ⟨fun r => G r, continuousOn_iff_continuous_domRestrict.1 hG⟩
  let p : RawCurve := q.comp ⟨ψ, hψc⟩
  rw [N1_2.ofFun_eq_ofRaw (f := F) (q := p) fun r => (h r r.2).symm,
    N1_2.ofFun_eq_ofRaw (f := G) (q := q) fun r => rfl]
  exact N6_3.ofRaw_comp_mono hψc hψm (Subtype.ext hφ.zero) (Subtype.ext hφ.one) fun _ => rfl

theorem sharedAny_of_shares {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (Ia : a.I = univ) (Ib : b.I = univ) (h : Shares a.pos b.pos) : a.sharedAny b := by
  obtain ⟨s, u, hsu, H⟩ := h
  have emb := proper_embedding hb
  have hmem : ∀ x ∈ Icc s u, ∃ y, b.pos y = a.pos x := fun x hx => H ⟨x, hx, rfl⟩
  choose! κ hκ using hmem
  have κc : ContinuousOn κ (Icc s u) := by
    rw [emb.isInducing.continuousOn_iff]
    exact ha.cont.continuousOn.congr fun x hx => hκ x hx
  have κi : InjOn κ (Icc s u) := fun x hx y hy e => ha.inj (by rw [← hκ x hx, ← hκ y hy, e])
  have ls : s ∈ Icc s u := left_mem_Icc.2 hsu.le
  have rs : u ∈ Icc s u := right_mem_Icc.2 hsu.le
  have ne : κ s ≠ κ u := fun e => hsu.ne (κi ls rs e)
  have hus : 0 < u - s := sub_pos.2 hsu
  have hne : κ u - κ s ≠ 0 := sub_ne_zero.2 ne.symm
  have maps : MapsTo (fun r => s+(u-s)*r) (Icc (0:ℝ) 1) (Icc s u) := fun r hr =>
    ⟨le_add_of_nonneg_right (mul_nonneg hus.le hr.1), by
      have := mul_le_mul_of_nonneg_left hr.2 hus.le
      linarith⟩
  have inner : StrictMonoOn (fun r => s+(u-s)*r) (Icc (0:ℝ) 1) := fun x _ y _ hxy =>
    (add_lt_add_iff_left s).2 (mul_lt_mul_of_pos_left hxy hus)
  set φ : ℝ → ℝ := fun r => (κ (s+(u-s)*r) - κ s)/(κ u - κ s) with hφ
  have hφc : Clock φ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      have h2 := inner hx hy hxy
      rcases lt_or_gt_of_ne ne with l | l
      · have mono := κc.strictMonoOn_of_injOn_Icc hsu.le l.le κi
        have := mono (maps hx) (maps hy) h2
        exact div_lt_div_of_pos_right (sub_lt_sub_right this _) (sub_pos.2 l)
      · have anti := κc.strictAntiOn_of_injOn_Icc hsu.le l.le κi
        have := anti (maps hx) (maps hy) h2
        exact div_lt_div_of_neg_of_lt (sub_neg.2 l) (sub_lt_sub_right this _)
    · exact ((κc.comp (by fun_prop) maps).sub continuousOn_const).div_const _
    · simp [hφ]
    · simp only [hφ]
      rw [mul_one, add_sub_cancel, div_self hne]
  refine ⟨s, by simp [Ia], u, by simp [Ia], κ s, by simp [Ib], κ u, by simp [Ib], hsu, ne, ?_⟩
  unfold Passage.piece
  refine ofFun_clock ?_ hφc fun r hr => ?_
  · exact (OnePoint.continuous_coe.comp (hb.cont.comp (by fun_prop))).continuousOn
  · show pt (a.pos (s+(u-s)*r)) = pt (b.pos (κ s + (κ u - κ s) * φ r))
    have : κ s + (κ u - κ s) * φ r = κ (s+(u-s)*r) := by
      simp only [hφ]
      rw [mul_div_cancel₀ _ hne]
      ring
    rw [this, hκ _ (maps hr)]

/-! ### Changes of clock -/

/-- `u₁` is `u` run on another clock. -/
def Re (u u₁ : ℝ → ℂ) : Prop := ∃ ψ, Clock ψ ∧ EqOn u₁ (u ∘ ψ) (Icc 0 1)

theorem Re.refl (u : ℝ → ℂ) : Re u u :=
  ⟨id, ⟨fun _ _ _ _ h => h, continuousOn_id, rfl, rfl⟩, fun _ _ => rfl⟩

theorem clock_surj {ψ : ℝ → ℝ} (h : Clock ψ) : SurjOn ψ (Icc 0 1) (Icc 0 1) := by
  have := intermediate_value_Icc zero_le_one h.cont
  rwa [h.zero, h.one] at this

def stretch (ψ : ℝ → ℝ) (t : ℝ) : ℝ := if t < 0 then t else if t ≤ 1 then ψ t else t

theorem stretch_mid {ψ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : stretch ψ t = ψ t := by
  unfold stretch
  rw [if_neg ht.1.not_gt, if_pos ht.2]

theorem stretch_left {ψ : ℝ → ℝ} {t : ℝ} (ht : t < 0) : stretch ψ t = t := by
  unfold stretch
  rw [if_pos ht]

theorem stretch_right {ψ : ℝ → ℝ} {t : ℝ} (ht : 1 < t) : stretch ψ t = t := by
  unfold stretch
  rw [if_neg (by linarith : ¬ t < 0), if_neg ht.not_ge]

theorem stretch_mono {ψ : ℝ → ℝ} (h : Clock ψ) : StrictMono (stretch ψ) := by
  intro a b hab
  rcases lt_or_ge a 0 with a0 | a0
  · rw [stretch_left a0]
    rcases lt_or_ge b 0 with b0 | b0
    · rwa [stretch_left b0]
    rcases le_or_gt b 1 with b1 | b1
    · rw [stretch_mid ⟨b0, b1⟩]
      exact a0.trans_le (h.maps ⟨b0, b1⟩).1
    · rwa [stretch_right b1]
  have b0 : 0 ≤ b := a0.trans hab.le
  rcases le_or_gt a 1 with a1 | a1
  · rw [stretch_mid ⟨a0, a1⟩]
    rcases le_or_gt b 1 with b1 | b1
    · rw [stretch_mid ⟨b0, b1⟩]
      exact h.mono ⟨a0, a1⟩ ⟨b0, b1⟩ hab
    · rw [stretch_right b1]
      exact (h.maps ⟨a0, a1⟩).2.trans_lt b1
  · rw [stretch_right a1, stretch_right (a1.trans hab)]
    exact hab

theorem stretch_surj {ψ : ℝ → ℝ} (h : Clock ψ) : Function.Surjective (stretch ψ) := by
  intro y
  rcases lt_or_ge y 0 with y0 | y0
  · exact ⟨y, stretch_left y0⟩
  rcases le_or_gt y 1 with y1 | y1
  · obtain ⟨x, hx, e⟩ := clock_surj h ⟨y0, y1⟩
    exact ⟨x, by rw [stretch_mid hx, e]⟩
  · exact ⟨y, stretch_right y1⟩

theorem extPath_re {u u₁ : ℝ → ℂ} {ψ : ℝ → ℝ} (h : Clock ψ) (e : EqOn u₁ (u ∘ ψ) (Icc 0 1)) :
    extPath u₁ = extPath u ∘ stretch ψ := by
  have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have r : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  funext t
  show extPath u₁ t = extPath u (stretch ψ t)
  rcases lt_or_ge t 0 with t0 | t0
  · rw [stretch_left t0, extPath_left _ t0.le, extPath_left _ t0.le, e l]
    show u (ψ 0) + _ = _
    rw [h.zero]
  rcases le_or_gt t 1 with t1 | t1
  · rw [stretch_mid ⟨t0, t1⟩, extPath_mid _ ⟨t0, t1⟩, extPath_mid _ (h.maps ⟨t0, t1⟩), e ⟨t0, t1⟩]
    rfl
  · rw [stretch_right t1, extPath_right _ t1.le, extPath_right _ t1.le, e r]
    show u (ψ 1) + _ = _
    rw [h.one]

theorem Re.range_eq {u u₁ : ℝ → ℂ} (h : Re u u₁) : range (extPath u₁) = range (extPath u) := by
  obtain ⟨ψ, hψ, e⟩ := h
  rw [extPath_re hψ e]
  exact (stretch_surj hψ).range_comp _

theorem Shares.of_comp {f g : ℝ → ℂ} {e : ℝ → ℝ} (m : StrictMono e) (su : Function.Surjective e)
    (h : Shares (f ∘ e) g) : Shares f g := by
  obtain ⟨s, u, hsu, H⟩ := h
  refine ⟨e s, e u, m hsu, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := su y
  exact H ⟨x, ⟨m.le_iff_le.1 hy.1, m.le_iff_le.1 hy.2⟩, rfl⟩

theorem shares_range {f g g' : ℝ → ℂ} (e : range g' = range g) (h : Shares f g') : Shares f g := by
  unfold Shares at h ⊢
  rwa [e] at h

theorem above_range {f f' g g' : ℝ → ℂ} (ef : range f' = range f) (eg : range g' = range g)
    (h : Above f g) : Above f' g' := by
  unfold Above upSet at h ⊢
  rwa [ef, eg]

theorem range_add_const (f : ℝ → ℂ) (c : ℂ) :
    range (fun t => f t + c) = (fun z => z + c) '' range f :=
  range_comp (fun z => z + c) f

theorem Re.range_add {u u₁ : ℝ → ℂ} (h : Re u u₁) (c : ℂ) :
    range (fun t => extPath u₁ t + c) = range (fun t => extPath u t + c) := by
  rw [range_add_const, range_add_const, h.range_eq]

theorem Re.cross {m h : ℝ} {u u₁ : ℝ → ℂ} (r : Re u u₁) (C : Cross m h u) : Cross m h u₁ := by
  obtain ⟨ψ, hψ, e⟩ := r
  have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have r : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (C.cont.comp hψ.cont hψ.maps).congr e
  · intro s hs t ht est
    rw [e hs, e ht] at est
    exact hψ.mono.injOn hs ht (C.inj (hψ.maps hs) (hψ.maps ht) est)
  · rw [e l]
    show u (ψ 0) = _
    rw [hψ.zero]
    exact C.zero
  · intro t ht
    rw [e ht]
    exact C.re _ (hψ.maps ht)
  · rw [e r]
    show (u (ψ 1)).re = _
    rw [hψ.one]
    exact C.one

theorem Re.lt {m : ℝ} {u u₁ : ℝ → ℂ} (r : Re u u₁) (H : ∀ t ∈ Ico (0:ℝ) 1, (u t).re < m) :
    ∀ t ∈ Ico (0:ℝ) 1, (u₁ t).re < m := by
  obtain ⟨ψ, hψ, e⟩ := r
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self ht
  have r : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [e ht']
  refine H _ ⟨(hψ.maps ht').1, ?_⟩
  have := hψ.mono ht' r ht.2
  rwa [hψ.one] at this

theorem Re.av {u u₁ : ℝ → ℂ} {P : ℂ → Prop} (r : Re u u₁) (H : ∀ t ∈ Ioo (0:ℝ) 1, P (u t)) :
    ∀ t ∈ Ioo (0:ℝ) 1, P (u₁ t) := by
  obtain ⟨ψ, hψ, e⟩ := r
  intro t ht
  rw [e (Ioo_subset_Icc_self ht)]
  exact H _ (hψ.maps' ht)

theorem Walls.reparam {m d f : ℝ} {u v u₁ v₁ : ℝ → ℂ} (W : Walls m d f u v) (ru : Re u u₁)
    (rv : Re v v₁) : Walls m d f u₁ v₁ := by
  refine ⟨W.hm, W.hdf, W.hfd, ru.cross W.U, rv.cross W.V, ru.lt W.ult, rv.lt W.vlt,
    ru.av (P := fun z => ∀ j : ℤ, z ≠ (d : ℂ) * I + turn j ∧ z ≠ (f : ℂ) * I + turn j) W.uav,
    rv.av (P := fun z => ∀ j : ℤ, z ≠ (d : ℂ) * I + turn j ∧ z ≠ (f : ℂ) * I + turn j) W.vav,
    above_range ru.range_eq rv.range_eq W.ab,
    above_range (rv.range_add _) ru.range_eq W.ba, ?_, ?_⟩
  · intro h
    obtain ⟨ψ, hψ, e⟩ := ru
    rw [extPath_re hψ e] at h
    exact W.nsh (shares_range rv.range_eq (h.of_comp (stretch_mono hψ) (stretch_surj hψ)))
  · intro h
    obtain ⟨χ, hχ, e⟩ := rv
    have eq : (fun t => extPath v₁ t + turn (-1)) =
        (fun t => extPath v t + turn (-1)) ∘ stretch χ := by
      rw [extPath_re hχ e]
      rfl
    rw [eq] at h
    exact W.nsh' (shares_range ru.range_eq (h.of_comp (stretch_mono hχ) (stretch_surj hχ)))

theorem lev_re {u v u₁ v₁ : ℝ → ℂ} (ru : Re u u₁) (rv : Re v v₁) : lev u₁ v₁ = lev u v := by
  have : through u₁ v₁ = through u v := by
    funext z
    ext n
    have e : range (line u₁ v₁ n) = range (line u v n) := by
      by_cases hn : n % 2 = 0
      · have a : ∀ x y : ℝ → ℂ, line x y n = fun t => extPath x t + turn (n / 2) := fun x y => by
          funext t
          simp only [line, if_pos hn]
        rw [a, a, ru.range_add]
      · have a : ∀ x y : ℝ → ℂ, line x y n = fun t => extPath y t + turn (n / 2) := fun x y => by
          funext t
          simp only [line, if_neg hn]
        rw [a, a, rv.range_add]
    show z ∈ range (line u₁ v₁ n) ↔ z ∈ range (line u v n)
    rw [e]
  unfold lev
  rw [this]

theorem Re.base {f : ℝ} {u u₁ : ℝ → ℂ} (r : Re u u₁) (B : Base f u) : Base f u₁ := by
  obtain ⟨ψ, hψ, e⟩ := r
  intro t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
  have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [e ht']
  refine B _ ⟨?_, (hψ.maps ht').2⟩
  have := hψ.mono l ht' ht.1
  rwa [hψ.zero] at this

/-! ### A curve along a path -/

def curveOf (y : ℝ → ℂ) : Curve := Curve.ofFun fun t => pt (y t)

theorem curveOf_spec {m h : ℝ} {y : ℝ → ℂ} (Y : Cross m h y) :
    (curveOf y).Simple ∧ pole ∉ (curveOf y).trace ∧ Re y (uc (curveOf y)) ∧
      (curveOf y).start = pt (y 0) ∧ (curveOf y).finish = pt (y 1) := by
  have hc : ContinuousOn (fun t => pt (y t)) (Icc 0 1) :=
    OnePoint.continuous_coe.comp_continuousOn Y.cont
  have hi : InjOn (fun t => pt (y t)) (Icc 0 1) := fun s hs t ht e =>
    Y.inj hs ht (OnePoint.coe_injective e)
  obtain ⟨ψ, hψ, e⟩ := N29_7Fin.run_ofFun hc hi
  have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have r : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have er : ∀ t ∈ Icc (0:ℝ) 1, (curveOf y).run t = pt (y (ψ t)) := e
  let p : RawCurve := ⟨fun u => pt (y u), hc.comp_continuous continuous_subtype_val Subtype.prop⟩
  have hpi : Function.Injective p := fun u v h => Subtype.ext (hi u.2 v.2 h)
  have hs : (curveOf y).Simple := by
    unfold curveOf
    rw [N1_2.ofFun_eq_ofRaw (f := fun t => pt (y t)) (q := p) fun _ => rfl]
    exact N4_5B.simple_ofRaw hpi
  refine ⟨hs, ?_, ⟨ψ, hψ, fun t ht => ?_⟩, ?_, ?_⟩
  · rintro ⟨t, ht, h'⟩
    rw [er t ht] at h'
    exact OnePoint.coe_ne_infty _ h'
  · show value ((curveOf y).run t) = y (ψ t)
    rw [er t ht]
    rfl
  · show (curveOf y).run 0 = _
    rw [er 0 l, hψ.zero]
  · show (curveOf y).run 1 = _
    rw [er 1 r, hψ.one]

/-! ### Crossing pairs and walls -/

theorem arc_ok {F : Frame} {Z : Curve} {h : ℝ} (hm : 0 < F.modulus) (hZ : Z.Simple)
    (pZ : pole ∉ Z.trace) (C : Cross F.modulus h (uc Z))
    (lt : ∀ t ∈ Ico (0:ℝ) 1, (uc Z t).re < F.modulus)
    (av : ∀ t ∈ Ioo (0:ℝ) 1, ∀ j : ℤ, uc Z t ≠ (F.driver : ℂ) * I + turn j ∧
      uc Z t ≠ (F.force : ℂ) * I + turn j)
    (s : Bool) (hh : h = if s then F.force else F.driver) :
    Z.Simple ∧ Z.start = F.start s ∧ Z.finish ∈ F.oneEdge ∧ Z.trace ⊆ closure F.strip ∧
      Z.firstTime F.oneEdge = 1 ∧ ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (F.start e))) ∉ Z.openTrace := by
  have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have r : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨hZ, ?_, ?_, ?_, ?_, ?_⟩
  · show Z.run 0 = pt ((if s then F.force else F.driver) * Complex.I)
    rw [run_eq_pt pZ l, C.zero, hh]
  · exact ⟨uc Z 1, C.one, (run_eq_pt pZ r).symm⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [run_eq_pt pZ ht]
    have h3 : uc Z t ∈ closure {z : ℂ | z.re ∈ Ioo 0 F.modulus} := by
      have e : {z : ℂ | z.re ∈ Ioo 0 F.modulus} = re ⁻¹' Ioo 0 F.modulus := rfl
      rw [e, Complex.closure_preimage_re, closure_Ioo hm.ne]
      exact C.re t ht
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h3, rfl⟩
  · unfold Curve.firstTime
    refine le_antisymm (csInf_le ⟨0, ?_⟩ (mem_insert _ _)) (le_csInf (insert_nonempty _ _) ?_)
    · rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    · rintro x (rfl | ⟨hx, hA⟩)
      · exact le_rfl
      by_contra hlt
      obtain ⟨z, hz, e⟩ := hA
      rw [run_eq_pt pZ hx] at e
      have : z = uc Z x := OnePoint.coe_injective e
      rw [this] at hz
      exact (lt x ⟨hx.1, not_le.1 hlt⟩).ne hz
  · rintro j e ⟨t, ht, hr⟩
    rw [run_eq_pt pZ (Ioo_subset_Icc_self ht)] at hr
    have hr' : uc Z t = deck j (value (F.start e)) := OnePoint.coe_injective hr
    rw [deck_eq] at hr'
    cases e
    · exact (av t ht j).1 hr'
    · exact (av t ht j).2 hr'

theorem plower_of_above {a b : Passage} (ha : ProperLine a.pos) (hb : ProperLine b.pos)
    (h : Above a.pos b.pos) : plower a b :=
  ⟨Above.down_subset ha hb h, Above.up_subset ha hb h, Above.dual ha hb h, h⟩

theorem xing_of_walls {F : Frame} {R : Bool → Set Sph} {X Y : Curve}
    (hX : X.Simple) (hY : Y.Simple) (pX : pole ∉ X.trace) (pY : pole ∉ Y.trace)
    (W : Walls F.modulus F.driver F.force (uc X) (uc Y)) (B : Base F.force (uc X))
    (rX : X.finish ∈ R false) (rY : Y.finish ∈ R true) : Xing F R (X,Y) := by
  refine ⟨⟨?_, ?_, ?_⟩, rX, rY⟩
  · intro s
    cases s
    · exact arc_ok W.hm hX pX W.U W.ult W.uav false rfl
    · exact arc_ok W.hm hY pY W.V W.vlt W.vav true rfl
  · rw [Set.disjoint_left]
    rintro _ ⟨⟨t, ht, rfl⟩, hne⟩ ⟨z, ⟨y, hy, rfl⟩, hz⟩
    change pt ((y:ℂ) * Complex.I) = X.run t at hz
    rw [run_eq_pt pX ht] at hz
    have hz' : (y:ℂ) * Complex.I = uc X t := OnePoint.coe_injective hz
    have t0 : t ≠ 0 := fun e => hne (by rw [e]; rfl)
    refine B t ⟨lt_of_le_of_ne ht.1 t0.symm, ht.2⟩ (by rw [← hz']; simp) ?_
    rw [← hz']
    simpa using hy
  · intro j
    have pa : ProperLine (extPath (uc X)) := W.U.properLine W.hm
    have pb : ProperLine (extPath (uc Y)) := W.V.properLine W.hm
    have P : ∀ (Z : Curve), ProperLine (extPath (uc Z)) → ∀ k : ℤ,
        ProperLine (ptr (F.extendedLine Z) k).pos := fun Z hz k => by
      rw [pos_ptr]
      exact proper_add hz (fullTurn * k)
    have tj : turn (-1) + turn (j+1) = turn j := by
      rw [← turn_add]
      congr 1
      ring
    have eq : (fun t => (extPath (uc Y) t + turn (-1)) + turn (j+1)) =
        fun t => extPath (uc Y) t + turn j := by
      funext t
      rw [add_assoc, tj]
    have A1 : Above (ptr (F.extendedLine X) j).pos (ptr (F.extendedLine Y) j).pos := by
      rw [pos_ptr, pos_ptr]
      exact Above.add W.ab (fullTurn * j)
    have A2 : Above (ptr (F.extendedLine Y) j).pos (ptr (F.extendedLine X) (j+1)).pos := by
      rw [pos_ptr, pos_ptr, ← eq]
      exact Above.add W.ba (fullTurn * ((j+1 : ℤ) : ℝ))
    refine ⟨plower_of_above (P X pa j) (P Y pb j) A1,
      plower_of_above (P Y pb j) (P X pa (j+1)) A2, ?_, ?_⟩
    · intro h
      have := shares_of_sharedAny (P X pa j) (P Y pb j) h
      rw [pos_ptr, pos_ptr] at this
      exact W.nsh (Shares.add this)
    · intro h
      have := shares_of_sharedAny (P Y pb j) (P X pa (j+1)) h
      rw [pos_ptr, pos_ptr, ← eq] at this
      exact W.nsh' (Shares.add this)

theorem walls_of_xing {F : Frame} (hm : 0 < F.modulus) (hs : F.force - F.driver ∈ Ioo 0 fullTurn)
    {R : Bool → Set Sph} {X Y : Curve} (h : Xing F R (X,Y)) :
    X.Simple ∧ Y.Simple ∧ pole ∉ X.trace ∧ pole ∉ Y.trace ∧
      Walls F.modulus F.driver F.force (uc X) (uc Y) ∧ Base F.force (uc X) := by
  obtain ⟨⟨ha, hd, hl⟩, -, -⟩ := h
  have hX : X.Simple ∧ X.start = F.start false ∧ X.finish ∈ F.oneEdge ∧
      X.trace ⊆ closure F.strip ∧ X.firstTime F.oneEdge = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (F.start e))) ∉ X.openTrace := ha false
  have hY : Y.Simple ∧ Y.start = F.start true ∧ Y.finish ∈ F.oneEdge ∧
      Y.trace ⊆ closure F.strip ∧ Y.firstTime F.oneEdge = 1 ∧
      ∀ j : ℤ, ∀ e : Bool, pt (deck j (value (F.start e))) ∉ Y.openTrace := ha true
  obtain ⟨pX, pY⟩ := no_pole F X Y ⟨hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1⟩
    ⟨hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1⟩ (fun j => ⟨(hl j).1, (hl j).2.1⟩)
  have CX : Cross F.modulus F.driver (uc X) :=
    cross_uc hm hX.1 pX hX.2.1 hX.2.2.1 hX.2.2.2.1
  have CY : Cross F.modulus F.force (uc Y) :=
    cross_uc hm hY.1 pY hY.2.1 hY.2.2.1 hY.2.2.2.1
  have lt : ∀ (Z : Curve) (h : ℝ), Cross F.modulus h (uc Z) → pole ∉ Z.trace →
      Z.firstTime F.oneEdge = 1 → ∀ t ∈ Ico (0:ℝ) 1, (uc Z t).re < F.modulus := by
    intro Z h C pZ f1 t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self ht
    refine lt_of_le_of_ne (C.re t ht').2 fun e => ?_
    have : Z.firstTime F.oneEdge ≤ t := by
      unfold Curve.firstTime
      refine csInf_le ⟨0, ?_⟩ (mem_insert_of_mem _ ⟨ht', uc Z t, e, (run_eq_pt pZ ht').symm⟩)
      rintro x (rfl | hx)
      · exact zero_le_one
      · exact hx.1.1
    rw [f1] at this
    exact absurd ht.2 this.not_gt
  have av : ∀ (Z : Curve), pole ∉ Z.trace →
      (∀ j : ℤ, ∀ e : Bool, pt (deck j (value (F.start e))) ∉ Z.openTrace) →
      ∀ t ∈ Ioo (0:ℝ) 1, ∀ j : ℤ, uc Z t ≠ (F.driver : ℂ) * I + turn j ∧
        uc Z t ≠ (F.force : ℂ) * I + turn j := by
    intro Z pZ H t ht j
    constructor
    · intro e
      refine H j false ⟨t, ht, ?_⟩
      rw [run_eq_pt pZ (Ioo_subset_Icc_self ht), e, deck_eq]
      rfl
    · intro e
      refine H j true ⟨t, ht, ?_⟩
      rw [run_eq_pt pZ (Ioo_subset_Icc_self ht), e, deck_eq]
      rfl
  have pa : ProperLine (extPath (uc X)) := CX.properLine hm
  have pb : ProperLine (extPath (uc Y)) := CY.properLine hm
  have P : ∀ (Z : Curve), ProperLine (extPath (uc Z)) → ∀ k : ℤ,
      ProperLine (ptr (F.extendedLine Z) k).pos := fun Z hz k => by
    rw [pos_ptr]
    exact proper_add hz (fullTurn * k)
  have e1 : (-1 : ℤ) + 1 = 0 := rfl
  have ab : Above (extPath (uc X)) (extPath (uc Y)) := by
    have : range (ptr (F.extendedLine Y) 0).pos ⊆
        closure (upSet (ptr (F.extendedLine X) 0).pos) := (hl 0).1.2.2.2
    rw [pos_ptr, pos_ptr] at this
    simp only [turn_zero', add_zero] at this
    exact this
  have ba : Above (fun t => extPath (uc Y) t + turn (-1)) (extPath (uc X)) := by
    have : range (ptr (F.extendedLine X) ((-1)+1)).pos ⊆
        closure (upSet (ptr (F.extendedLine Y) (-1)).pos) := (hl (-1)).2.1.2.2.2
    rw [pos_ptr, pos_ptr, e1] at this
    simp only [turn_zero', add_zero] at this
    exact this
  refine ⟨hX.1, hY.1, pX, pY, ⟨hm, by linarith [hs.1], by linarith [hs.2], CX, CY,
    lt X _ CX pX hX.2.2.2.2.1, lt Y _ CY pY hY.2.2.2.2.1,
    av X pX hX.2.2.2.2.2, av Y pY hY.2.2.2.2.2, ab, ba, ?_, ?_⟩, ?_⟩
  · intro h
    refine (hl 0).2.2.1 (sharedAny_of_shares (P X pa 0) (P Y pb 0) rfl rfl ?_)
    rw [pos_ptr, pos_ptr]
    simpa only [turn_zero', add_zero] using h
  · intro h
    refine (hl (-1)).2.2.2 (sharedAny_of_shares (P Y pb (-1)) (P X pa ((-1)+1)) rfl rfl ?_)
    rw [pos_ptr, pos_ptr, e1]
    simpa only [turn_zero', add_zero] using h
  · intro t ht re0 him
    have ht' : t ∈ Icc (0:ℝ) 1 := Ioc_subset_Icc_self ht
    have l : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have dj := Set.disjoint_left.1 hd
    refine @dj (X.run t) ⟨⟨t, ht', rfl⟩, fun e => ?_⟩
      ⟨_, ⟨(uc X t).im, him, rfl⟩, ?_⟩
    · exact ht.1.ne' (hX.1 ht' l e)
    · show pt (((uc X t).im : ℂ) * Complex.I) = X.run t
      rw [run_eq_pt pX ht']
      congr 1
      exact Complex.ext (by simp [re0]) (by simp)

/-! ### Closeness -/

open IGBlueprint.Lib.CurveBorel in
theorem near_of_fd {y : ℝ → ℂ} (hy : ContinuousOn y (Icc 0 1)) {X' : Curve}
    (pX' : pole ∉ X'.trace) (r : Re y (uc X')) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ X'' : Curve, pole ∉ X''.trace → X'.fd X'' < δ → Near ε (uc X'') y := by
  letI := sphMetric
  obtain ⟨ψ, hψ, e⟩ := r
  set K : Set Sph := (fun z : ℂ => (z : Sph)) '' (y '' Icc 0 1) with hK
  set V : Set Sph := (fun z : ℂ => (z : Sph)) '' thickening ε (y '' Icc 0 1) with hV
  have Kc : IsCompact K := (isCompact_Icc.image_of_continuousOn hy).image OnePoint.continuous_coe
  have Vo : IsOpen V := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_thickening
  have KV : K ⊆ V := image_mono (self_subset_thickening hε _)
  have Sc : IsCompact (K ×ˢ Vᶜ) := Kc.prod Vo.isClosed_compl.isCompact
  have pos : ∀ p ∈ K ×ˢ Vᶜ, (0:ℝ) < sdist p.1 p.2 := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    have ne : x ≠ w := fun h => hw (h ▸ KV hx)
    have : 0 < sarg x w := by
      have := dist_pos.2 ne
      rw [sph_dist] at this
      linarith
    show 0 < sdist x w
    rw [sdist_eq]
    exact mul_pos two_pos (Real.arcsin_pos.2 this)
  obtain ⟨δ, δ0, hδ⟩ := Sc.exists_forall_le' N17_2Moves.continuous_sdist.continuousOn pos
  refine ⟨δ, δ0, fun X'' p'' hfd t ht => ?_⟩
  have h1 : matchCost X'.rep X''.rep < δ := by
    rwa [← dist_ofRaw, IGBlueprint.Lib.CurveMeas.ofRaw_rep, IGBlueprint.Lib.CurveMeas.ofRaw_rep,
      dist_eq_fd]
  obtain ⟨c, hc⟩ := exists_mc_lt h1
  set u := c.symm ⟨t, ht⟩ with hu
  have h2 : sdist (X'.rep u) (X''.rep (c u)) < δ := (le_mc _ _ c u).trans_lt hc
  have cu : c u = ⟨t, ht⟩ := by simp [hu]
  have r1 : X'.rep u = pt (y (ψ u)) := by
    have : X'.run u = X'.rep u := by
      rw [N17_2Window.run_eq, projIcc_of_mem zero_le_one u.2]
    rw [← this, run_eq_pt pX' u.2, e u.2]
    rfl
  have r2 : X''.rep (c u) = X''.run t := by
    rw [cu, N17_2Window.run_eq, projIcc_of_mem zero_le_one ht]
  rw [r1, r2] at h2
  have hmem : X''.run t ∈ V := by
    by_contra hn
    have : (pt (y (ψ u)), X''.run t) ∈ K ×ˢ Vᶜ :=
      ⟨⟨_, ⟨ψ u, hψ.maps u.2, rfl⟩, rfl⟩, hn⟩
    exact absurd (hδ _ this) h2.not_ge
  obtain ⟨z, hz, ez⟩ := hmem
  have : z = uc X'' t := by
    rw [run_eq_pt p'' ht] at ez
    exact OnePoint.coe_injective ez
  rw [this, mem_thickening_iff] at hz
  obtain ⟨_, ⟨s, hs, rfl⟩, hd⟩ := hz
  exact ⟨s, hs, by rwa [← dist_eq_norm]⟩

theorem Near.re {δ : ℝ} {a b b₁ : ℝ → ℂ} (h : Near δ a b) (r : Re b b₁) : Near δ a b₁ := by
  obtain ⟨ψ, hψ, e⟩ := r
  intro t ht
  obtain ⟨s', hs', h'⟩ := h t ht
  obtain ⟨s, hs, es⟩ := clock_surj hψ hs'
  refine ⟨s, hs, ?_⟩
  rw [e hs]
  show ‖a t - b (ψ s)‖ < δ
  rwa [es]

/-- The largest number of lines through one point. -/
def level (X Y : Curve) : ℕ := lev (uc X) (uc Y)

/-- The first clause of `deformation`. -/
theorem deform_xing (F : Frame) (hm : 0 < F.modulus) (hs : F.force - F.driver ∈ Ioo 0 fullTurn)
    (R : Bool → Set Sph) :
    ∀ X Y, Xing F R (X,Y) → 0 < level X Y →
      ∃ X', Xing F R (X',Y) ∧ ∃ δ > 0, ∀ X'', X'.fd X'' < δ → Xing F R (X'',Y) →
        ∃ Y', Xing F R (X'',Y') ∧ ∃ η > 0, ∀ Y'', Y'.fd Y'' < η → Xing F R (X'',Y'') →
          level X'' Y'' < level X Y := by
  intro X Y h hl
  obtain ⟨sX, sY, pX, pY, W, B⟩ := walls_of_xing hm hs h
  obtain ⟨u', W', B', u1, δ, δ0, H⟩ := drop W B hl
  obtain ⟨sX', pX', rX, -, fX⟩ := curveOf_spec W'.U
  have fin : (curveOf u').finish ∈ R false := by
    have : (curveOf u').finish = X.finish := by
      rw [fX, u1]
      exact (run_eq_pt pX ⟨zero_le_one, le_rfl⟩).symm
    rw [this]
    exact h.2.1
  refine ⟨curveOf u', xing_of_walls sX' sY pX' pY (W'.reparam rX (Re.refl _)) (rX.base B') fin h.2.2,
    ?_⟩
  obtain ⟨δ', δ'0, hδ'⟩ := near_of_fd W'.U.cont pX' rX δ0
  refine ⟨δ', δ'0, fun X'' hfd h'' => ?_⟩
  obtain ⟨sX'', -, pX'', -, Wa, Ba⟩ := walls_of_xing hm hs h''
  obtain ⟨v', Wv, v1, η, η0, K⟩ := H (uc X'') Wa Ba (hδ' X'' pX'' hfd)
  obtain ⟨sY', pY', rY, -, fY⟩ := curveOf_spec Wv.V
  have finY : (curveOf v').finish ∈ R true := by
    have : (curveOf v').finish = Y.finish := by
      rw [fY, v1]
      exact (run_eq_pt pY ⟨zero_le_one, le_rfl⟩).symm
    rw [this]
    exact h.2.2
  refine ⟨curveOf v', xing_of_walls sX'' sY' pX'' pY' (Wv.reparam (Re.refl _) rY) Ba h''.2.1 finY,
    ?_⟩
  obtain ⟨η', η'0, hη'⟩ := near_of_fd Wv.V.cont pY' rY η0
  refine ⟨η', η'0, fun Y'' hfd' h3 => ?_⟩
  obtain ⟨-, -, -, pY'', Wb, -⟩ := walls_of_xing hm hs h3
  exact K (uc Y'') Wb (hη' Y'' pY'' hfd')

end IGBlueprint.Lib.N77_4
