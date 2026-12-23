import IGBlueprint.Lib.N72_7FinDefs
import IGBlueprint.Lib.N72_5FinLap
import IGBlueprint.Lib.N72_6FinJoi
import IGBlueprint.Lib.N72_3FinKnd
import IGBlueprint.Lib.N77_3FinPull
import IGBlueprint.Lib.N6_5FinRef
import IGBlueprint.Lib.N50_2FinEjn

/-!
# Node 72.7: the places on the banks

`foot_time`: the right bank passes the foot. `start_time`: the left bank passes the start of the lap, above and at the critical weight. `lap_run`: at the critical weight the left
bank runs before that on the copy of the lap from the foot on.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_3Fin (Fit T Good real_cl raw_int)
open IGBlueprint.Lib.N57_2Fin (rim_of)

local notation "I" => unitInterval

theorem cone_pole : coneProjection pole = pt 1 := by
  rw [N72_5Fin.cone_cu (y := pole) (OnePoint.infty_ne_coe _), show N72_3Fin.Lap.cu pole = 0 from N72_3Fin.Lap.cu_pole, mul_zero, Complex.exp_zero]

theorem one_disc : pt 1 ∉ disc := by
  rintro ⟨z, hz, e⟩
  rw [OnePoint.coe_injective e] at hz
  have h : ‖(1 : ℂ)‖ < 1 := by simpa [D] using hz
  simp at h

theorem start_join {A R : Curve} (h : A.finish = R.start) : (A.join R).start = A.start := by
  obtain ⟨θ, hθ, e, -⟩ := N60_4Fin.join_split h
  conv_rhs => rw [← e]
  rw [N60_4Fin.part_start]; rfl

/-- The end of the first part of a join, at an inner time. -/
theorem join_time {A R : Curve} (h : A.finish = R.start) (h0 : A.finish ≠ (A.join R).start) (h1 : A.finish ≠ (A.join R).finish) :
    ∃ θ ∈ Ioo (0 : ℝ) 1, (A.join R).run θ = A.finish ∧ (A.join R).part 0 θ = A := by
  obtain ⟨θ, hθ, e, -⟩ := N60_4Fin.join_split h
  have h2 : (A.join R).run θ = A.finish := by rw [← N60_4Fin.part_finish _ 0 θ, e]
  refine ⟨θ, ⟨hθ.1.lt_of_ne fun e0 => h0 ?_, hθ.2.lt_of_ne fun e0 => h1 ?_⟩, h2, e⟩
  · rw [← h2, ← e0]; rfl
  · rw [← h2, e0]; rfl

variable {p : ConeProfile} {S : WalkTests} {x : DiskPair} {d : ConeCollision}

theorem bank_ends (hs : shape p x (banks p x)) (s : Side) : (banks p x s).start = pt 0 ∧ (banks p x s).finish = pole := by
  have h1 := hs.2.2.1.1.1 s
  exact ⟨h1.2.1.trans hs.2.1, h1.2.2.trans (N72_6Fin.lift_facts hs).1⟩

/-- The walls of the old band do not reach the source. -/
theorem old_ne (hg : Good p x.1) (hd : d.record p x) (s : Side) {y : Sph} (hy : y ∈ (d.old s).trace) : y ≠ pt 0 := fun e =>
  hg.old_lift.zero (e ▸ N47_2Fin.rim_trace (N47_2Fin.pre_of_ordered (N72_5Fin.rec_old hg hd).1.1) (rim_of hy))

theorem lap_start (hd : d.record p x) : d.lap.start = d.embed (realPt 0) ∧ d.lap.finish = d.embed (realPt (-1)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -, -, -, -, -, -, h2, -⟩ := hd.1
  have hE : ContinuousOn d.embed (closure half) := h1.2
  have hc : ContinuousOn (fun u : ℝ => realPt (0 + u * (-1 - 0))) (Icc 0 1) :=
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
  have h3 : (linePiece 0 (-1)).map d.embed = Curve.ofFun fun u => d.embed (realPt (0 + u * (-1 - 0))) :=
    N62_7Fin.map_ofFun hc (hE.comp hc fun u _ => real_cl _)
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked (hE.comp hc fun u _ => real_cl _)
  rw [h2, h3]
  exact ⟨hκ.start.trans (by simp), hκ.finish.trans (by simp)⟩

theorem lap_old (hc : OldLap d S p x) (h2 : d.remainder.start = d.lap.finish) : d.lap.trace ⊆ (d.old .right).trace := by
  rw [hc.1]
  obtain ⟨θ, hθ, e, -⟩ := N60_4Fin.join_split (X := d.lap) (Y := d.remainder) h2.symm
  intro y hy
  rw [← e, N15_1.trace_part _ le_rfl hθ.1 hθ.2] at hy
  exact image_mono (Icc_subset_Icc le_rfl hθ.2) hy

/-- **The right bank passes the foot.** -/
theorem foot_time (hg : Good p x.1) (hs : shape p x (banks p x)) (hd : Cur p S x d) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (banks p x .right).run t = d.embed (realPt d.foot) := by
  obtain ⟨-, -, h1, -, -, h2, -, h3, h4, -⟩ := hd.glu
  have h5 : d.remainder.start = d.lap.finish := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  obtain ⟨e1, e2⟩ := bank_ends hs .right
  have hq0 := old_ne hg hd.rcd .right (lap_old hd.lap h5 h3.1)
  have hj : ((d.walls .right).map d.embed).finish = ((d.lap.between (d.embed (realPt d.foot)) d.lap.finish).join d.remainder).start := by
    have h6 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).start = d.embed (realPt d.foot) :=
      (N60_4Fin.part_start _ _ _).trans (N47_2Fin.first_run h3.1)
    have h7 : (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).finish = d.lap.finish :=
      (N60_4Fin.part_finish _ _ _).trans (N47_2Fin.first_run ⟨1, N47_2Fin.mem1, rfl⟩)
    rw [h1, start_join (h7.trans h5.symm), h6]
  obtain ⟨θ, hθ, e, -⟩ := join_time hj (by rw [← h2, e1, h1]; exact hq0) (by
    rw [← h2, e2, h1]; intro e; rw [e, cone_pole] at h4; exact one_disc h4)
  exact ⟨θ, hθ, by rw [h2, e, h1]⟩

/-- **The left bank passes the start of the lap.** `θ` cuts it in the wall of the disk and the old bank. -/
theorem start_time (hg : Good p x.1) (hp : Fit p) (hs : shape p x (banks p x)) (hd : Cur p S x d) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (banks p x .left).run t = d.lap.start ∧ (banks p x .left).part 0 t = (d.walls .left).map d.embed := by
  obtain ⟨-, -, -, h1, h2, -, h3, -⟩ := hd.glu
  obtain ⟨e1, e2⟩ := bank_ends hs .left
  have h0 : d.lap.start ≠ pt 0 := by rw [← h1, h2]; exact old_ne hg hd.rcd .left ⟨0, N47_2Fin.mem0, rfl⟩
  have hn : d.lap.start ≠ pole := fun e => by
    obtain ⟨a, b⟩ := N72_5Fin.emb_zero hg hd.rcd
    obtain ⟨a', b'⟩ := lap_start hd.rcd
    have h4 : coneProjection d.lap.finish = pt 1 := by rw [b', b, ← a, ← a', e, cone_pole]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, c1, c2⟩ := hd.lap
    rcases (N72_3Fin.crit_le hp).lt_or_eq with h | h
    · have := c1 h; rw [h4] at this; exact one_disc this
    · exact (c2 h.symm).2 h4
  obtain ⟨θ, hθ, e, e'⟩ := join_time h2 (by rw [← h3, e1, h1]; exact h0) (by rw [← h3, e2, h1]; exact hn)
  exact ⟨θ, hθ, by rw [h3, e, h1], by rw [h3, e']⟩

/-- Above the critical weight the start of the lap lies over an inner point. -/
theorem start_disc (hg : Good p x.1) (hd : Cur p S x d) (hc : crit p.K < p.c) : coneProjection d.lap.start ∈ disc := by
  obtain ⟨a, b⟩ := N72_5Fin.emb_zero hg hd.rcd
  obtain ⟨a', b'⟩ := lap_start hd.rcd
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, c1, -⟩ := hd.lap
  have := c1 hc
  rwa [b', b, ← a, ← a'] at this

/-- Points of the line one turn apart have the same image in the disc. -/
theorem cone_turn (hd : d.record p x) (y : ℝ) : coneProjection (d.embed (realPt (y + 1))) = coneProjection (d.embed (realPt y)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h2, -, -, -, h3, -⟩ := hd.1
  have h4 : ∀ z : ℝ, coneProjection (d.embed (realPt z)) = d.chart (IGBlueprint.ConeCollision.raw (realPt z)) := fun z => by
    have := h3 (real_cl z); rw [h2] at this; exact this
  have h5 := raw_int y 1
  rw [Int.cast_one] at h5
  rw [h4, h4, h5]

theorem cone_cont : ContinuousOn coneProjection {y | y ≠ pt 0} := fun y hy => by
  have h : ContinuousAt (fun y => pt (Complex.exp (Complex.I * N72_3Fin.Lap.cu y))) y :=
    OnePoint.continuous_coe.continuousAt.comp (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul (N72_3Fin.Lap.cu_cont hy)))
  exact (h.congr (Filter.eventually_of_mem (isOpen_ne.mem_nhds hy) fun z hz => (N72_5Fin.cone_cu hz).symm)).continuousWithinAt

theorem disc_op : IsOpen (disc : Set Sph) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

theorem line_sub (a b : ℝ) : (linePiece a b).trace ⊆ closure half := by
  rw [N62_7Fin.Slit.line_trace]; rintro _ ⟨y, -, rfl⟩; exact real_cl y

theorem map_tr {c : Curve} {f : SphereMap} (hf : ContinuousOn f c.trace) : (c.map f).trace = f '' c.trace := by
  have h : ContinuousOn (fun u => f (c.run u)) (Icc 0 1) := hf.comp (N17_2Window.continuous_run c).continuousOn fun u hu => ⟨u, hu, rfl⟩
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked h
  refine (hκ.trace).trans ?_
  show (fun u => f (c.run u)) '' _ = f '' (c.run '' _)
  rw [image_image]

theorem line_rev (a b : ℝ) : (linePiece a b).rev = linePiece b a := by
  obtain ⟨q, hq, h1⟩ := N43_3Fin.line_eq a b
  rw [hq, N17_2Rev.rev_ofRaw]
  refine (N1_2.ofFun_eq_ofRaw (q := N17_2Rev.revRaw q) fun u => ?_).symm
  rw [N17_2Rev.revRaw_apply, h1]
  congr 1; rw [unitInterval.coe_symm_eq]; ring

/-- **At the critical weight the left bank runs on the copy of the lap** before the start of the lap. -/
theorem lap_run (hg : Good p x.1) (hp : Fit p) (hd : Cur p S x d) (hc : p.c = crit p.K) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (h0 : (banks p x .left).part 0 t = (d.walls .left).map d.embed) :
    ∃ v ∈ Ioo (0 : ℝ) t, (banks p x .left).run v = d.embed (realPt (1+d.foot)) ∧
      ((banks p x .left).part v t).map coneProjection = (d.lap.between (d.embed (realPt d.foot)) d.lap.finish).map coneProjection := by
  have hr : p.r = p.a₀ := by rw [← N72_3Fin.crit_iff hp]; exact hc
  obtain ⟨a1, -, a2, a3, -, -, -, -, -, a4, -, -, a5, -⟩ := hd.rcd.2.1
  obtain ⟨b, hb, b1, -⟩ := a5 hr
  obtain ⟨g1, g2, g3, g4, g5, -, -, g6, g7, -⟩ := hd.glu
  have hE : ContinuousOn d.embed (closure half) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1.2
  have hEp : d.embed pole = pt 0 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := hd.rcd.1; exact h1
  have hW : (d.walls .left).trace ⊆ closure half := fun y hy => hd.root.inside (Or.inr (Or.inl hy))
  have hWm : ∀ u ∈ I, (d.walls .left).run u ∈ closure half := fun u hu => hW ⟨u, hu, rfl⟩
  have hrc := N17_2Window.continuous_run (d.walls .left)
  have hF : ContinuousOn (fun u => d.embed ((d.walls .left).run u)) (Icc 0 1) := hE.comp hrc.continuousOn hWm
  obtain ⟨κ, hκ⟩ := N62_7Fin.exists_clocked hF
  set O := (d.walls .left).map d.embed with hO
  have hrun : ∀ u ∈ Icc (0 : ℝ) 1, O.run (κ u) = d.embed ((d.walls .left).run u) := hκ.run
  have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have hfb : (d.walls .left).run b = realPt (1 + d.foot) := by
    rw [← N60_4Fin.part_start _ b 1, b1]
    exact (N59_1Fin.line_simple (by have := a1.1; linarith : (1 + d.foot) ≠ 0)).2
  have hOb : O.run (κ b) = d.embed (realPt (1 + d.foot)) := by rw [hrun b hbI, hfb]
  have hturn := cone_turn hd.rcd d.foot
  rw [add_comm] at hturn
  have hrem : d.remainder.start = d.lap.finish := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
  have hq0 : coneProjection (d.embed (realPt d.foot)) ≠ pt 0 := by
    rw [N72_5Fin.cone_cu (old_ne hg hd.rcd .right (lap_old hd.lap hrem g6.1))]
    exact fun e => Complex.exp_ne_zero _ (OnePoint.coe_injective e)
  have hκI : κ b ∈ Icc (0 : ℝ) 1 := hκ.maps hbI
  have h1 : 0 < κ b := hκI.1.lt_of_ne fun e => hq0 (by
    rw [← hturn, ← hOb, ← e]
    show coneProjection O.start = _
    rw [g2, N72_5Fin.cone_zero])
  have h2 : κ b < 1 := hκI.2.lt_of_ne fun e => by
    obtain ⟨k1, k2⟩ := N72_5Fin.emb_zero hg hd.rcd
    obtain ⟨k1', k2'⟩ := lap_start hd.rcd
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, c2⟩ := hd.lap
    have k3 := (c2 hc).1
    have k4 : coneProjection (d.embed (realPt d.foot)) = coneProjection d.lap.finish := by
      rw [← hturn, ← hOb, e, k2', k2, ← k1, ← k1']
      exact congrArg _ g4
    rw [← k4] at k3
    exact disjoint_left.1 (disjoint_frontier_iff_isOpen.2 disc_op) k3 g7
  have hpart : ∀ u ∈ Icc (0 : ℝ) 1, O.run u = (banks p x .left).run (t * u) := fun u hu => by
    rw [← h0, N17_1Fin.part_run _ ⟨ht.1.le, ht.2.le⟩ hu]
  refine ⟨t * κ b, ⟨mul_pos ht.1 h1, mul_lt_of_lt_one_right ht.1 h2⟩, by rw [← hpart _ hκI, hOb], ?_⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsub : Icc b 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hb.1.le le_rfl
  have hZ : (banks p x .left).part (t * κ b) t = ((d.walls .left).part b 1).map d.embed := by
    have e1 := N47_2Fin.part_of (d := O) hb.2.le (hκ.cont.mono hsub) (hκ.mono.mono hsub) fun u hu => hrun u (hsub hu)
    rw [N60_4Fin.part_map hb.1.le hb.2.le le_rfl (hE.mono hW), ← e1, ← h0, N50_2Fin.TailE.part_part _ ⟨ht.1.le, ht.2.le⟩ hκI (hκ.maps h1I), hκ.one, mul_one]
  have hbt : d.lap.between (d.embed (realPt d.foot)) d.lap.finish = (linePiece d.foot (-1)).map d.embed := by
    have e1 := congrArg Curve.rev a4
    rw [N6_5Fin.rev_rev] at e1
    rw [← e1, N77_3Fin.Sup.map_rev (hE.mono (line_sub _ _)), line_rev]
  have hne : ∀ y ∈ Icc (-1 : ℝ) 0, coneProjection (d.embed (realPt y)) ≠ pt 0 := fun y hy => by
    have e2 : d.embed (realPt y) ∈ d.lap.trace := by
      have e3 : d.lap = (linePiece 0 (-1)).map d.embed := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hd.rcd.1; exact h
      rw [e3, map_tr (hE.mono (line_sub _ _)), N72_3Fin.Pair.lapF.1]
      exact ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [N72_5Fin.cone_cu (old_ne hg hd.rcd .right (lap_old hd.lap hrem e2))]
    exact fun e => Complex.exp_ne_zero _ (OnePoint.coe_injective e)
  have hne' : ∀ y ∈ Icc (-1 : ℝ) 1, d.embed (realPt y) ≠ pt 0 := fun y hy e => by
    rcases le_total y 0 with h | h
    · exact hne y ⟨hy.1, h⟩ (by rw [e, N72_5Fin.cone_zero])
    · refine hne (y - 1) ⟨by linarith, by linarith [hy.2]⟩ ?_
      rw [← cone_turn hd.rcd, sub_add_cancel, e, N72_5Fin.cone_zero]
  have hcomp : ∀ a c : ℝ, a ∈ Icc (-1 : ℝ) 1 → c ∈ Icc (-1 : ℝ) 1 →
      ((linePiece a c).map d.embed).map coneProjection = Curve.ofFun fun u => coneProjection (d.embed (realPt (a + u * (c - a)))) := fun a c ha hc => by
    have m : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (c - a) ∈ Icc (-1 : ℝ) 1 := fun u hu => by
      constructor <;> nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hc.1), mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ha.1), mul_nonneg hu.1 (sub_nonneg.2 hc.2),
        mul_nonneg (sub_nonneg.2 hu.2) (sub_nonneg.2 ha.2)]
    have c0 : ContinuousOn (fun u : ℝ => realPt (a + u * (c - a))) (Icc 0 1) :=
      (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
    have c1 : ContinuousOn (fun u : ℝ => d.embed (realPt (a + u * (c - a)))) (Icc 0 1) := hE.comp c0 fun u _ => real_cl _
    have c2 : ContinuousOn (fun u : ℝ => coneProjection (d.embed (realPt (a + u * (c - a))))) (Icc 0 1) :=
      cone_cont.comp c1 fun u hu => hne' _ (m u hu)
    unfold linePiece
    rw [N62_7Fin.map_ofFun c0 c1, N62_7Fin.map_ofFun c1 c2]
  have hf := a1.1
  have hf' := a1.2
  rw [hZ, b1, hbt, hcomp _ _ ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩, hcomp _ _ ⟨hf.le, by linarith⟩ ⟨le_rfl, by norm_num⟩]
  congr 1
  funext u
  rw [← cone_turn hd.rcd (d.foot + u * (-1 - d.foot)), show d.foot + u * (-1 - d.foot) + 1 = 1 + d.foot + u * (0 - (1 + d.foot)) by ring]

end IGBlueprint.Lib.N72_7Fin
