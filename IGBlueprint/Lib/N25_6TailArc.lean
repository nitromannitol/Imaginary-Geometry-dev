import IGBlueprint.Lib.N25_6FreshTail
import IGBlueprint.Lib.N25_6SeparatedCuts
import IGBlueprint.Lib.N30_1Arc

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib InteractingSLE.Foundations.ThetaCurve
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
open scoped Classical

/-- The strictly increasing exhaustion clocks form an open upper end.
A finite or infinite upper endpoint gives a continuous increasing
parameter of the entire tail on the half-open unit interval. -/
def tailClock (E : ℕ→ℝ) (s u : ℝ) : ℝ :=
  if BddAbove (range E) then s+(sSup (range E)-s)*u else s+u/(1-u)

theorem tailClock_spec {E : ℕ→ℝ} (hE : StrictMono E) {s : ℝ} (hs : ∃ n,s≤E n) :
    let f := tailClock E s
    ContinuousOn f (Ico 0 1) ∧ StrictMonoOn f (Ico 0 1) ∧ f 0=s ∧
      f '' Ico 0 1={t | s≤t ∧ ∃ n,t≤E n} := by
  unfold tailClock
  by_cases hb : BddAbove (range E)
  · simp only [if_pos hb]
    let T := sSup (range E)
    have hET (n : ℕ) : E n<T := lt_csSup_of_lt hb (mem_range_self (n+1)) (hE (Nat.lt_succ_self n))
    have hsT : s<T := by obtain ⟨n,hn⟩ := hs;exact hn.trans_lt (hET n)
    have hLive (t : ℝ) : (∃ n,t≤E n)↔t<T := by
      constructor
      · rintro ⟨n,hn⟩;exact hn.trans_lt (hET n)
      · intro ht
        obtain ⟨v,⟨n,rfl⟩,hv⟩ := (lt_csSup_iff hb (range_nonempty E)).1 ht
        exact ⟨n,hv.le⟩
    let f (u : ℝ) := s+(T-s)*u
    change ContinuousOn f (Ico 0 1) ∧ StrictMonoOn f (Ico 0 1) ∧ f 0=s ∧ f '' Ico 0 1=_
    refine ⟨(continuous_const.add (continuous_const.mul continuous_id)).continuousOn,?_,by simp [f],?_⟩
    · intro u hu v hv huv
      show s+(T-s)*u<s+(T-s)*v
      linarith [mul_lt_mul_of_pos_left huv (sub_pos.2 hsT)]
    · ext t
      constructor
      · rintro ⟨u,hu,rfl⟩
        refine ⟨by dsimp [f];nlinarith [hu.1,sub_pos.2 hsT],(hLive _).2 ?_⟩
        dsimp [f]
        nlinarith [mul_lt_mul_of_pos_left hu.2 (sub_pos.2 hsT)]
      · rintro ⟨ht,hLiveT⟩
        have htT := (hLive t).1 hLiveT
        refine ⟨(t-s)/(T-s),⟨div_nonneg (sub_nonneg.2 ht) (sub_pos.2 hsT).le,
          (div_lt_one (sub_pos.2 hsT)).2 (by linarith)⟩,?_⟩
        dsimp [f]
        field_simp [sub_ne_zero.2 hsT.ne']
        ring
  · simp only [if_neg hb]
    have hLive (t : ℝ) : ∃ n,t≤E n := by
      by_contra hn
      apply hb
      exact ⟨t,by rintro _ ⟨n,rfl⟩;exact (not_le.1 (fun h=>hn ⟨n,h⟩)).le⟩
    let f (u : ℝ) := s+u/(1-u)
    have hden (u : ℝ) (hu : u∈Ico (0:ℝ) 1) : 0<1-u := sub_pos.2 hu.2
    change ContinuousOn f (Ico 0 1) ∧ StrictMonoOn f (Ico 0 1) ∧ f 0=s ∧ f '' Ico 0 1=_
    refine ⟨continuousOn_const.add (continuousOn_id.div (continuousOn_const.sub continuousOn_id)
      (fun u hu=>(hden u hu).ne')),?_,by simp [f],?_⟩
    · intro u hu v hv huv
      have h : u/(1-u)<v/(1-v) := by
        apply (div_lt_div_iff₀ (hden u hu) (hden v hv)).2
        nlinarith
      show s+u/(1-u)<s+v/(1-v)
      linarith
    · ext t
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨le_add_of_nonneg_right (div_nonneg hu.1 (hden u hu).le),hLive _⟩
      · rintro ⟨ht,_⟩
        let u := (t-s)/(1+t-s)
        have hd : 0<1+t-s := by linarith
        have hu : u∈Ico (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.2 ht) hd.le,(div_lt_one hd).2 (by linarith)⟩
        refine ⟨u,hu,?_⟩
        have he : 1-u=1/(1+t-s) := by dsimp [u]; field_simp [hd.ne'];ring
        dsimp [f]
        rw [he]
        dsimp [u]
        field_simp [hd.ne']
        ring

theorem exists_tail_clock {E : ℕ→ℝ} (hE : StrictMono E) {s : ℝ} (hs : ∃ n,s≤E n) :
    ∃ f : ℝ→ℝ,ContinuousOn f (Ico 0 1) ∧ StrictMonoOn f (Ico 0 1) ∧ f 0=s ∧
      f '' Ico 0 1={t | s≤t ∧ ∃ n,t≤E n} :=
  ⟨tailClock E s,tailClock_spec hE hs⟩

/-- The physical cursor is continuous on the whole live clock,
using any later compact record for a neighborhood of the point. -/
theorem continuousOn_live_cursor {U : Window} {z : ℂ} {γ : Ray}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hC : Ray.consistent (exhauster (around U z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n)) :
    ContinuousOn (Ray.atPoint U z γ) {t | Ray.live (around U z) γ t} := by
  intro t ht
  obtain ⟨n,hn⟩ := ht
  have hlt := hn.trans_lt (adjacent_strict_record hEx hC hAd n).1
  have h := (atPoint_past_continuous hEx hC hAd (s:=Ray.endTime (around U z) γ (n+1)) ⟨n+1,le_rfl⟩).1
  exact (h.continuousAt (Iic_mem_nhds hlt)).continuousWithinAt

/-- A fresh landing tail has a genuine simple planar arc with the
actual launch and receiving point as its endpoints. No finite terminal
clock is assumed. -/
theorem exists_landing_arc {U : Window} {z x : ℂ} {γ : Ray} {s : ℝ}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hC : Ray.consistent (exhauster (around U z)) γ)
    (hAd : ∀ n,(γ n).admissibleTo (Ray.endTime (around U z) γ n))
    (hs : Ray.live (around U z) γ s)
    (hInj : InjOn (Ray.atPoint U z γ) {t | s≤t ∧ Ray.live (around U z) γ t})
    (hNo : ∀ t,Ray.live (around U z) γ t→Ray.atPoint U z γ t≠x)
    (hLand : ∀ ε : ℝ,0<ε→∃ i,∀ t,Ray.live (around U z) γ t→
      Ray.endTime (around U z) γ i<t→sdist (pt (Ray.atPoint U z γ t)) (pt x)<ε) :
    ∃ w : ℝ→ℂ,IsArcFrom w (Ray.atPoint U z γ s) x ∧
      (arc w=insert x (Ray.atPoint U z γ '' {t | s≤t ∧ Ray.live (around U z) γ t})) ∧
      ∀ u, w u=if u<1 then Ray.atPoint U z γ (tailClock (Ray.endTime (around U z) γ) s u) else x := by
  let E := Ray.endTime (around U z) γ
  have hE : StrictMono E := strictMono_nat_of_lt_succ fun n=>(adjacent_strict_record hEx hC hAd n).1
  let f := tailClock E s
  obtain ⟨hfc,hfm,hf0,hf⟩ := tailClock_spec (E:=E) hE hs
  replace hf : f '' Ico 0 1={t | s≤t ∧ ∃ n,t≤E n} := hf
  replace hf0 : f 0=s := hf0
  let P := Ray.atPoint U z γ
  let w (t : ℝ) := if t<1 then P (f t) else x
  have hfmaps : MapsTo f (Ico 0 1) {t | s≤t ∧ Ray.live (around U z) γ t} := by
    intro t ht
    show f t∈{t | s≤t ∧ ∃ n,t≤E n}
    rw [←hf]
    exact mem_image_of_mem f ht
  have hw0 : w 0=P s := by
    simp only [w,if_pos (show (0:ℝ)<1 by norm_num)]
    exact congrArg P hf0
  have hw1 : w 1=x := by simp [w]
  have hPc := continuousOn_live_cursor hEx hC hAd
  have hwc0 : ContinuousOn w (Ico 0 1) :=
    (hPc.comp hfc (fun t ht=>(hfmaps ht).2)).congr (fun t ht=>if_pos ht.2)
  have hwc1 : ContinuousWithinAt w (Icc 0 1) 1 := by
    rw [ContinuousWithinAt,hw1,Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨i,hi⟩ := eventual_in_ball_of_landing hLand hε
    obtain ⟨j,hj⟩ := hs
    let n := max i j + 1
    have hn : s≤E n := hj.trans (hE.monotone (by dsimp [n];omega))
    have hin : E i<E n := hE (by dsimp [n];omega)
    have hmem : E n∈f '' Ico 0 1 := by rw [hf];exact ⟨hn,n,le_rfl⟩
    obtain ⟨a,ha,haE⟩ := hmem
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha.2),self_mem_nhdsWithin] with t ht hti
    by_cases ht1 : t<1
    · have htI : t∈Ico (0:ℝ) 1 := ⟨hti.1,ht1⟩
      have hft : E n<f t := lt_of_eq_of_lt haE.symm (hfm ha htI ht)
      simpa [w,ht1,Metric.mem_ball] using hi (f t) (hfmaps htI).2 (hin.trans hft)
    · simp [w,ht1,hε]
  have hwc : ContinuousOn w (Icc 0 1) := by
    intro t ht
    by_cases h : t<1
    · have hc := hwc0 t ⟨ht.1,h⟩
      have hEq : 𝓝[Icc (0:ℝ) 1] t=𝓝[Ico (0:ℝ) 1] t := by
        have hset : Ico (0:ℝ) 1=Iio 1∩Icc 0 1 := by ext q; simp; grind
        rw [hset,nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds h))]
      change Tendsto w (𝓝[Icc (0:ℝ) 1] t) (𝓝 (w t))
      rw [hEq]
      exact hc
    · have he : t=1 := le_antisymm ht.2 (not_lt.1 h)
      exact he.symm ▸ hwc1
  have hwi : InjOn w (Icc 0 1) := by
    intro a ha b hb he
    rcases lt_or_eq_of_le ha.2 with ha1|rfl <;> rcases lt_or_eq_of_le hb.2 with hb1|rfl
    · have he' : P (f a)=P (f b) := by simpa [w,ha1,hb1] using he
      exact hfm.injOn ⟨ha.1,ha1⟩ ⟨hb.1,hb1⟩ (hInj (hfmaps ⟨ha.1,ha1⟩) (hfmaps ⟨hb.1,hb1⟩) he')
    · exact (hNo _ (hfmaps ⟨ha.1,ha1⟩).2 (by simpa [w,ha1] using he)).elim
    · exact (hNo _ (hfmaps ⟨hb.1,hb1⟩).2 (by simpa [w,hb1] using he.symm)).elim
    · rfl
  refine ⟨w,⟨hwc,hwi,hw0,hw1⟩,?_,fun _=>rfl⟩
  ext y
  constructor
  · rintro ⟨t,ht,rfl⟩
    by_cases h : t<1
    · exact Or.inr ⟨f t,hfmaps ⟨ht.1,h⟩,(if_pos h).symm⟩
    · exact Or.inl (if_neg h)
  · rintro (rfl|⟨t,ht,rfl⟩)
    · exact ⟨1,by simp,hw1⟩
    · have ht' : t∈f '' Ico 0 1 := hf.symm ▸ ht
      obtain ⟨a,ha,rfl⟩ := ht'
      exact ⟨a,⟨ha.1,ha.2.le⟩,if_pos ha.2⟩

end IGBlueprint.Lib.N25_6
