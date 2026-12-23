import IGBlueprint.Lib.N35_1Growth
import IGBlueprint.Lib.CurvePartClock

/-! Node 35.1: two rays with the same readings have the same curves. The visit times are
matched in order, the matching is extended to all live times by cuts, and every stopped curve
of one ray is a reparametrization of the same stopped curve of the other. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_1

/-! ### Matching two dense sets of times -/

/-- `M` pairs times of two clocks in order, and its two sides are dense. -/
structure Matching351 (p q : ℝ → Prop) (M : ℝ → ℝ → Prop) : Prop where
  live : ∀ t s, M t s → p t ∧ q s
  order : ∀ t s t' s', M t s → M t' s' → (t < t' ↔ s < s')
  left : ∀ s t, s < t → p t → ∃ u v, s < u ∧ u < t ∧ M u v
  right : ∀ s t, s < t → q t → ∃ u v, s < v ∧ v < t ∧ M u v
  down : ∀ s t, s ≤ t → p t → p s
  down' : ∀ s t, s ≤ t → q t → q s
  up : ∀ t, p t → ∃ t', t < t' ∧ p t'
  up' : ∀ t, q t → ∃ t', t < t' ∧ q t'

def cut351 (M : ℝ → ℝ → Prop) (t : ℝ) := sSup {v | ∃ u < t, M u v}

namespace Matching351

variable {p q : ℝ → Prop} {M : ℝ → ℝ → Prop} (h : Matching351 p q M)

include h in
theorem swap : Matching351 q p (fun s t => M t s) where
  live s t hm := (h.live t s hm).symm
  order s t s' t' hm hm' := (h.order t s t' s' hm hm').symm
  left s t hst ht := by
    obtain ⟨u, v, h1, h2, hm⟩ := h.right s t hst ht
    exact ⟨v, u, h1, h2, hm⟩
  right s t hst ht := by
    obtain ⟨u, v, h1, h2, hm⟩ := h.left s t hst ht
    exact ⟨v, u, h1, h2, hm⟩
  down := h.down'
  down' := h.down
  up := h.up'
  up' := h.up

include h in
theorem nonempty {t : ℝ} (ht : p t) : {v | ∃ u < t, M u v}.Nonempty := by
  obtain ⟨u, v, -, hu, hm⟩ := h.left (t - 1) t (by linarith) ht
  exact ⟨v, u, hu, hm⟩

include h in
theorem le_of_later {t u v : ℝ} (htu : t ≤ u) (hm : M u v) :
    ∀ v' ∈ {v | ∃ u < t, M u v}, v' ≤ v := by
  rintro v' ⟨u', hu', hm'⟩
  exact ((h.order u' v' u v hm' hm).1 (hu'.trans_le htu)).le

include h in
theorem bdd {t : ℝ} (ht : p t) : BddAbove {v | ∃ u < t, M u v} := by
  obtain ⟨t', htt', ht'⟩ := h.up t ht
  obtain ⟨u, v, h1, -, hm⟩ := h.left t t' htt' ht'
  exact ⟨v, h.le_of_later h1.le hm⟩

include h in
theorem cut_le {t u v : ℝ} (ht : p t) (htu : t ≤ u) (hm : M u v) : cut351 M t ≤ v :=
  csSup_le (h.nonempty ht) (h.le_of_later htu hm)

include h in
theorem le_cut {t u v : ℝ} (ht : p t) (hut : u < t) (hm : M u v) : v ≤ cut351 M t :=
  le_csSup (h.bdd ht) ⟨u, hut, hm⟩

include h in
theorem cut_lt {t t' : ℝ} (htt' : t < t') (ht' : p t') : cut351 M t < cut351 M t' := by
  have ht := h.down t t' htt'.le ht'
  obtain ⟨u, v, h1, h2, hm⟩ := h.left t t' htt' ht'
  obtain ⟨u', v', h1', h2', hm'⟩ := h.left u t' h2 ht'
  exact (h.cut_le ht h1.le hm).trans_lt
    (((h.order u v u' v' hm hm').1 h1').trans_le (h.le_cut ht' h2' hm'))

include h in
theorem cut_live {t : ℝ} (ht : p t) : q (cut351 M t) := by
  obtain ⟨t', htt', ht'⟩ := h.up t ht
  obtain ⟨u, v, h1, -, hm⟩ := h.left t t' htt' ht'
  exact h.down' _ v (h.cut_le ht h1.le hm) (h.live u v hm).2

include h in
theorem cut_eq {t s : ℝ} (hm : M t s) : cut351 M t = s := by
  have ht := (h.live t s hm).1
  refine le_antisymm (h.cut_le ht le_rfl hm) (le_of_forall_lt fun c hc => ?_)
  obtain ⟨u, v, h1, h2, hm'⟩ := h.right c s hc (h.live t s hm).2
  exact h1.trans_le (h.le_cut ht ((h.order u v t s hm' hm).2 h2) hm')

include h in
theorem cut_cut {s : ℝ} (hs : q s) : cut351 M (cut351 (fun s t => M t s) s) = s := by
  set t := cut351 (fun s t => M t s) s with htdef
  have ht : p t := h.swap.cut_live hs
  rcases lt_trichotomy (cut351 M t) s with hlt | heq | hgt
  · obtain ⟨u, v, h1, h2, hm⟩ := h.right _ s hlt hs
    obtain ⟨u', v', h1', h2', hm'⟩ := h.right v s h2 hs
    have huu' : u < u' := (h.order u v u' v' hm hm').2 h1'
    have hu : u < t := huu'.trans_le (h.swap.le_cut hs h2' hm')
    exact absurd (h.le_cut ht hu hm) (not_le.2 h1)
  · exact heq
  · obtain ⟨v, ⟨u, hu, hm⟩, hv⟩ := exists_lt_of_lt_csSup (h.nonempty ht) hgt
    obtain ⟨u', ⟨v', hv', hm'⟩, huu'⟩ := exists_lt_of_lt_csSup (h.swap.nonempty hs) hu
    have := (h.order u v u' v' hm hm').1 huu'
    exact absurd (hv'.trans hv) (not_lt.2 this.le)

include h in
/-- The matching is continuous from the left, into the closed half line below the image. -/
theorem tendsto_cut {t : ℝ} (ht : p t) :
    Tendsto (cut351 M) (𝓝[<] t) (𝓝[≤] (cut351 M t)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨v, ⟨u, hu, hm⟩, hv⟩ := exists_lt_of_lt_csSup (h.nonempty ht) hc
      filter_upwards [Ioo_mem_nhdsLT hu] with x hx
      exact hv.trans_le (h.le_cut (h.down x t hx.2.le ht) hx.1 hm)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact (h.cut_lt hx ht).trans hc
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (h.cut_lt hx ht).le

include h in
/-- Two continuous paths which agree at matched times agree all along the matching. -/
theorem eq_cut {E : Type} [TopologicalSpace E] [T2Space E] {f g : ℝ → E}
    (hf : ∀ t, p t → ContinuousOn f (Iic t)) (hg : ∀ s, q s → ContinuousOn g (Iic s))
    (hfg : ∀ t s, M t s → f t = g s) {t : ℝ} (ht : p t) : f t = g (cut351 M t) := by
  set S := {u | ∃ v, M u v} ∩ Iio t with hS
  have hne : (𝓝[S] t).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨u, v, h1, h2, hm⟩ := h.left (t - ε) t (by linarith) ht
    refine ⟨u, ⟨⟨v, hm⟩, h2⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.2 h2)]
    linarith
  have h1 : Tendsto f (𝓝[S] t) (𝓝 (f t)) :=
    ((hf t ht) t self_mem_Iic).mono_left
      (nhdsWithin_mono t fun u hu => le_of_lt (show u < t from hu.2))
  have h2 : Tendsto (fun u => g (cut351 M u)) (𝓝[S] t) (𝓝 (g (cut351 M t))) :=
    ((hg _ (h.cut_live ht)) _ self_mem_Iic).tendsto.comp
      ((h.tendsto_cut ht).mono_left (nhdsWithin_mono t inter_subset_right))
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with u hu
  obtain ⟨v, hm⟩ := hu.1
  rw [h.cut_eq hm, hfg u v hm]

end Matching351

/-! ### The stopped curves -/

/-- The raw form of the path of a ray stopped at time `s`. -/
def stopped351 (e : PlaneRay) (s : ℝ) : ℝ → Sph :=
  fun t => if t ≤ 0 then pt 0 else pt (e.η (s + Real.log t))

theorem continuousOn_stopped {e : PlaneRay} {s : ℝ} (hc : ContinuousOn e.η (Iic s))
    (h0 : Tendsto e.η atBot (𝓝 0)) : ContinuousOn (stopped351 e s) unitInterval := by
  have hpt : Continuous pt := OnePoint.continuous_coe
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h | h
  · subst h
    have h1 : Tendsto (fun u => pt (e.η (s + Real.log u))) (𝓝[>] (0 : ℝ)) (𝓝 (pt 0)) :=
      (hpt.tendsto 0).comp (h0.comp (tendsto_atBot_add_const_left _ s Real.tendsto_log_nhdsGT_zero))
    have h2 : Tendsto (stopped351 e s) (𝓝[≥] (0 : ℝ)) (𝓝 (pt 0)) := by
      rw [← Ioi_insert, nhdsWithin_insert]
      refine tendsto_sup.2 ⟨?_, ?_⟩
      · have : stopped351 e s 0 = pt 0 := if_pos le_rfl
        exact this ▸ tendsto_pure_nhds _ _
      · refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        exact (if_neg (not_le.2 hu)).symm
    have h3 : stopped351 e s 0 = pt 0 := if_pos le_rfl
    show Tendsto (stopped351 e s) (𝓝[unitInterval] 0) (𝓝 (stopped351 e s 0))
    rw [h3]
    exact h2.mono_left (nhdsWithin_mono _ fun u hu => hu.1)
  · have hm : MapsTo (fun u => s + Real.log u) (unitInterval ∩ Ioi 0) (Iic s) := by
      intro u hu
      have := Real.log_nonpos hu.1.1 hu.1.2
      exact mem_Iic.2 (by linarith)
    have hl : ContinuousOn (fun u => s + Real.log u) (unitInterval ∩ Ioi 0) :=
      continuousOn_const.add (Real.continuousOn_log.mono fun u hu => ne_of_gt hu.2)
    have h1 : ContinuousOn (fun u => pt (e.η (s + Real.log u))) (unitInterval ∩ Ioi 0) :=
      hpt.comp_continuousOn (hc.comp hl hm)
    have h2 : ContinuousOn (stopped351 e s) (unitInterval ∩ Ioi 0) :=
      h1.congr fun u hu => if_neg (not_le.2 hu.2)
    exact (h2 t ⟨ht, h⟩).mono_of_mem_nhdsWithin
      (inter_mem_nhdsWithin _ (Ioi_mem_nhds h))

/-- A stopped curve whose times are moved by a strictly increasing map onto the earlier times
of the other stop is the same curve. -/
theorem prefixTo_eq {e e' : PlaneRay} {T T' : ℝ} {f g : ℝ → ℝ}
    (hc' : ContinuousOn e'.η (Iic T')) (h0' : Tendsto e'.η atBot (𝓝 0))
    (hf : ∀ s < T, f s < T') (hfT : f T = T') (hmono : ∀ s t, s < t → t ≤ T → f s < f t)
    (hg : ∀ v ≤ T', g v ≤ T ∧ f (g v) = v)
    (heq : ∀ s ≤ T, e.η s = e'.η (f s)) : e.prefixTo T = e'.prefixTo T' := by
  let φ : ℝ → ℝ := fun t => if t ≤ 0 then 0 else Real.exp (f (T + Real.log t) - T')
  have hle : ∀ s ≤ T, f s ≤ T' := by
    intro s hs
    rcases lt_or_eq_of_le hs with h | h
    · exact (hf s h).le
    · rw [h, hfT]
  have hlog : ∀ t ∈ unitInterval, T + Real.log t ≤ T := by
    intro t ht
    have := Real.log_nonpos ht.1 ht.2
    linarith
  have hmap : ∀ u ∈ unitInterval, φ u ∈ unitInterval := by
    intro u hu
    show (if u ≤ 0 then 0 else Real.exp (f (T + Real.log u) - T')) ∈ unitInterval
    split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
      have := hle _ (hlog u hu)
      linarith
  have hφ0 : φ 0 = 0 := if_pos le_rfl
  have hφ1 : φ 1 = 1 := by
    show (if (1 : ℝ) ≤ 0 then 0 else Real.exp (f (T + Real.log 1) - T')) = 1
    rw [if_neg (by norm_num), Real.log_one, add_zero, hfT, sub_self, Real.exp_zero]
  have hφm : MonotoneOn φ unitInterval := by
    intro u hu v hv huv
    rcases le_or_gt u 0 with h | h
    · have : φ u = 0 := if_pos h
      rw [this]
      exact (hmap v hv).1
    · have hv0 : 0 < v := h.trans_le huv
      show (if u ≤ 0 then 0 else _) ≤ (if v ≤ 0 then 0 else _)
      rw [if_neg (not_le.2 h), if_neg (not_le.2 hv0), Real.exp_le_exp]
      refine sub_le_sub_right ?_ _
      rcases eq_or_lt_of_le huv with h' | h'
      · rw [h']
      · have := Real.log_lt_log h h'
        exact (hmono _ _ (by linarith) (hlog v hv)).le
  have hφc : ContinuousOn φ unitInterval := by
    let Φ : unitInterval → unitInterval := fun u => ⟨φ u, hmap u u.2⟩
    have hm : Monotone Φ := fun u v huv => hφm u.2 v.2 huv
    have hsurj : Function.Surjective Φ := by
      intro y
      rcases eq_or_lt_of_le y.2.1 with h | h
      · refine ⟨0, Subtype.ext ?_⟩
        show φ 0 = y
        rw [hφ0, ← h]
      · have hv : T' + Real.log y ≤ T' := by
          have := Real.log_nonpos y.2.1 y.2.2
          linarith
        obtain ⟨hgT, hfg⟩ := hg _ hv
        have hmem : Real.exp (g (T' + Real.log y) - T) ∈ unitInterval :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith)⟩
        refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
        show (if Real.exp (g (T' + Real.log y) - T) ≤ 0 then 0 else
          Real.exp (f (T + Real.log (Real.exp (g (T' + Real.log y) - T))) - T')) = y
        rw [if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp, add_sub_cancel, hfg,
          add_sub_cancel_left, Real.exp_log h]
    exact continuousOn_iff_continuous_restrict.2
      (continuous_subtype_val.comp (hm.continuous_of_surjective hsurj))
  have hF : ContinuousOn (stopped351 e' T') unitInterval := continuousOn_stopped hc' h0'
  have hcomp := N5_2.ofFun_comp hF hmap hφc hφm hφ0 hφ1
  have hsame : ∀ t ∈ unitInterval, stopped351 e T t = (stopped351 e' T' ∘ φ) t := by
    intro t ht
    rcases le_or_gt t 0 with h | h
    · have h0 : φ t = 0 := if_pos h
      show stopped351 e T t = stopped351 e' T' (φ t)
      rw [h0]
      unfold stopped351
      rw [if_pos h, if_pos le_rfl]
    · have h1 : φ t = Real.exp (f (T + Real.log t) - T') := if_neg (not_le.2 h)
      show stopped351 e T t = stopped351 e' T' (φ t)
      rw [h1]
      unfold stopped351
      rw [if_neg (not_le.2 h), if_neg (not_le.2 (Real.exp_pos _)), Real.log_exp,
        add_sub_cancel, heq _ (hlog t ht)]
  show Curve.ofFun (stopped351 e T) = Curve.ofFun (stopped351 e' T')
  rw [← hcomp]
  exact N5_2.ofFun_congr hsame

/-! ### The two readings -/

theorem code_eq {a : ℂ} {R : ℝ} {w : ℕ → ℂ} {Y : ℕ → OpenPath} {lt : ℕ → ℕ → Prop}
    {X X' : Ray} (h : Read351 a R w Y lt X) (h' : Read351 a R w Y lt X') :
    Ray.code dWin X = Ray.code dWin X' := by
  obtain ⟨hvis, hord, hd, hc, ha⟩ := h
  obtain ⟨hvis', hord', hd', hc', ha'⟩ := h'
  have hinc : ∀ (Z : Ray), Ray.consistent (exhauster dWin) Z →
      (∀ n, (Z n).admissibleTo ((Z n).exitTime (exhauster dWin n))) →
      ∀ t, Ray.live dWin Z t → ∃ t', t < t' ∧ Ray.live dWin Z t' := by
    intro Z hZ hZa t ⟨n, hn⟩
    have hstep := endTime_step hZ hZa n
    refine ⟨_, hn.trans_lt (lt_of_le_of_ne hstep.1 fun heq => ?_), n+1, le_rfl⟩
    have hin : (Z n).η (Ray.endTime dWin Z n) ∈ closure (points (exhauster dWin n)) := by
      have hw : ContinuousWithinAt (Z n).η (Iio (Ray.endTime dWin Z n))
          (Ray.endTime dWin Z n) :=
        ((hZa n).1.2.2.1 _ self_mem_Iic).mono fun u hu => (show u < _ from hu).le
      have h1 := hw.mem_closure_image
        (show Ray.endTime dWin Z n ∈ closure (Iio (Ray.endTime dWin Z n)) by
          rw [closure_Iio]; exact self_mem_Iic)
      refine closure_mono ?_ h1
      rintro _ ⟨u, hu, rfl⟩
      exact (hZ n).1.2.1 u hu
    have h2 := (exhausts_disk.1 n).2.2 hin
    rw [hstep.2 _ le_rfl, heq] at h2
    exact (hZ (n+1)).1.1 h2
  have hdown : ∀ (Z : Ray) (s t : ℝ), s ≤ t → Ray.live dWin Z t → Ray.live dWin Z s :=
    fun Z s t hst ⟨n, hn⟩ => ⟨n, hst.trans hn⟩
  have hcont : ∀ (Z : Ray), Ray.consistent (exhauster dWin) Z →
      (∀ n, (Z n).admissibleTo ((Z n).exitTime (exhauster dWin n))) →
      ∀ t, Ray.live dWin Z t → ContinuousOn (Ray.atPoint dWin 0 Z) (Iic t) := by
    intro Z hZ hZa t ⟨n, hn⟩
    exact (((hZa n).1.2.2.1).mono (Iic_subset_Iic.2 hn)).congr
      fun s hs => atPoint_disk hZ hZa ((mem_Iic.1 hs).trans hn)
  set M : ℝ → ℝ → Prop := fun t s => ∃ i, At351 a R w X i t ∧ At351 a R w X' i s with hMdef
  have hM : Matching351 (Ray.live dWin X) (Ray.live dWin X') M := by
    refine ⟨fun t s ⟨i, h1, h2⟩ => ⟨h1.1, h2.1⟩, ?_, ?_, ?_, hdown X, hdown X',
      hinc X hc ha, hinc X' hc' ha'⟩
    · rintro t s t' s' ⟨i, h1, h2⟩ ⟨j, h3, h4⟩
      exact (hord i j t t' h1 h3).trans (hord' i j s s' h2 h4).symm
    · intro s t hst ht
      obtain ⟨i, u, h1, h2, hi⟩ := hd s t hst ht
      obtain ⟨v, hv⟩ := (hvis' i).2 ((hvis i).1 ⟨u, hi⟩)
      exact ⟨u, v, h1, h2, i, hi, hv⟩
    · intro s t hst ht
      obtain ⟨i, v, h1, h2, hi⟩ := hd' s t hst ht
      obtain ⟨u, hu⟩ := (hvis i).2 ((hvis' i).1 ⟨v, hi⟩)
      exact ⟨u, v, h1, h2, i, hu, hi⟩
  have hval : ∀ t, Ray.live dWin X t →
      Ray.atPoint dWin 0 X t = Ray.atPoint dWin 0 X' (cut351 M t) := by
    intro t ht
    refine hM.eq_cut (hcont X hc ha) (hcont X' hc' ha') (fun u v ⟨i, h1, h2⟩ => ?_) ht
    rw [h1.2, h2.2]
  funext n
  set T := Ray.endTime dWin X n with hT
  set T' := Ray.endTime dWin X' n with hT'
  set g := cut351 (fun s t => M t s) with hg
  have hTl : Ray.live dWin X T := ⟨n, le_rfl⟩
  have hfl : Ray.live dWin X' (cut351 M T) := hM.cut_live hTl
  have hgf : g (cut351 M T) = T := hM.swap.cut_cut hTl
  have hback : ∀ v, v ≤ cut351 M T → g v ≤ T ∧ cut351 M (g v) = v := by
    intro v hv
    refine ⟨?_, hM.cut_cut (hdown X' v _ hv hfl)⟩
    rcases lt_or_eq_of_le hv with h | h
    · exact hgf ▸ (hM.swap.cut_lt h hfl).le
    · rw [h, hgf]
  have hin : ∀ v < cut351 M T, Ray.atPoint dWin 0 X' v ∈ points (exhauster dWin n) := by
    intro v hv
    have hlt : g v < T := hgf ▸ hM.swap.cut_lt hv hfl
    have h := hval (g v) (hdown X _ T hlt.le hTl)
    rw [(hback v hv.le).2] at h
    rw [← h, atPoint_disk hc ha hlt.le]
    exact (hc n).1.2.1 _ hlt
  have hout : Ray.atPoint dWin 0 X' (cut351 M T) ∉ points (exhauster dWin n) := by
    rw [← hval T hTl, atPoint_disk hc ha le_rfl]
    exact (hc n).1.1
  have hexit : cut351 M T = T' := by
    rcases lt_trichotomy (cut351 M T) T' with h | h | h
    · refine absurd ?_ hout
      rw [atPoint_disk hc' ha' h.le]
      exact (hc' n).1.2.1 _ h
    · exact h
    · have h1 := hin T' h
      rw [atPoint_disk hc' ha' le_rfl] at h1
      exact absurd h1 (hc' n).1.1
  show (X n).prefixTo T = (X' n).prefixTo T'
  refine prefixTo_eq (f := cut351 M) (g := g) (ha' n).1.2.2.1 (ha' n).1.1
    (fun s hs => hexit ▸ hM.cut_lt hs hTl) hexit
    (fun s t hst ht => hM.cut_lt hst (hdown X t T ht hTl)) (fun v hv => hback v (hexit ▸ hv))
    fun s hs => ?_
  have h := hval s (hdown X s T hs hTl)
  have hs' : cut351 M s ≤ T' := by
    rcases lt_or_eq_of_le hs with h1 | h1
    · exact hexit ▸ (hM.cut_lt h1 hTl).le
    · rw [h1, hexit]
  rwa [atPoint_disk hc ha hs, atPoint_disk hc' ha' hs'] at h

variable {Ω : Type} [MeasurableSpace Ω] {a : ℂ} {R m θ : ℝ}
  {P : Measure Ω} {z w : ℕ → ℂ} {A B : View351 a R Ω}

theorem interpolate351 (d : Pair351 P m θ z w A B)
    (h : ∀ᵐ x ∂P, ∃ lt : ℕ → ℕ → Prop,
      Read351 a R w (A.sample.additional w x) lt (A.growth x) ∧
      Read351 a R w (A.sample.additional w x) lt (B.growth x)) :
    ∀ᵐ x ∂P, Ray.code dWin (A.growth x) = Ray.code dWin (B.growth x) :=
  h.mono fun _ ⟨_, h1, h2⟩ => code_eq h1 h2

end IGBlueprint.Lib.N35_1
