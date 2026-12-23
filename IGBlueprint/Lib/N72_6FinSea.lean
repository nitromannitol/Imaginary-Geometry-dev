import IGBlueprint.Lib.N72_4FinRec
import IGBlueprint.Lib.N72_6FinFoo
import IGBlueprint.Lib.N50_2FinEjn

/-!
# Node 72.6: the sides of the pair of banks

`seamed`: the record of 72.3 again, with the band from the root, the shape of the chosen pair, and `glued`.
The proofs of `glueS`, `reflectS` and `seamed` are those of `N72_3Fin.Rec4.glueS`, `reflectS` and `rooted` with these conclusions more.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_6Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem first_run prec_iff Whole)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_8Fin (Bas once_of)
open IGBlueprint.Lib.N64_5Fin
open IGBlueprint.Lib.N72_3Fin hiding banks shape markedWord markedLaw ConeCollision collisionTime oriented reflected reverseDriver Statement
open IGBlueprint.Lib.N72_3Fin.Rec4 (Rt)

local notation "I" => unitInterval


/-- The end of a simple join, from a point of the first curve on. -/
theorem tail_split {A R : Curve} (hj : A.finish = R.start) (hs : (A.join R).Simple) (hA : A.Simple) {n : ℝ} (hn : n ∈ I) {q : Sph} (hq : (A.join R).run n = q)
    (hqA : q ∈ A.trace) : (A.join R).part n 1 = (A.between q A.finish).join R := by
  obtain ⟨θ, hθ, e1, e2⟩ := N60_4Fin.join_split hj
  set a := ft A q with ha
  have haI : a ∈ I := ft_mem _ _
  have ea : A.run a = q := first_run hqA
  have hf : ft A A.finish = 1 := ft_simple hA mem1
  have h1 : θ * a ∈ I := ⟨mul_nonneg hθ.1 haI.1, (mul_le_of_le_one_right hθ.1 haI.2).trans hθ.2⟩
  have h2 : (A.join R).run (θ * a) = q := by
    rw [← ea, ← congrArg (fun C : Curve => C.run a) e1]
    show _ = ((A.join R).part 0 θ).run a
    rw [N17_1Fin.part_run _ hθ haI]
  have h3 : n = θ * a := hs hn h1 (hq.trans h2.symm)
  have h4 : A.between q A.finish = (A.join R).part n θ := by
    show A.part (ft A q) (ft A A.finish) = _
    rw [hf, ← ha]
    conv_lhs => rw [← e1]
    rw [N50_2Fin.TailE.part_part _ hθ haI mem1, h3, mul_one]
  have h5 := (N60_4Fin.join_adj (A.join R) (h3 ▸ mul_le_of_le_one_right hθ.1 haI.2) hθ.2 : ((A.join R).part n θ).join ((A.join R).part θ 1) = _).symm
  rw [e2] at h5
  rw [h4]; exact h5

/-- What holds at the increasing collision, for each field. -/
def HitS (p : ConeProfile) (r : Radial) : Prop :=
  ∀ g : DiskField, ∃ J, shape p (r, g) J ∧ ∃ d : ConeCollision, d.record p (r, g) ∧ Rt p d ∧ glued d p (r, g)

/-- The gluing. -/
theorem glueS : ∀ p, Fit p → ∀ r, Sound p r → r.resume (T p r) → ∀ E W X R Y Z q V, Old r (T p r) E W X R →
    Root p.K (p.r = p.a₀) (r.rest (T p r)) Y Z q V → E (realPt q) ∉ (W .left).trace → coneProjection (E (realPt q)) ∈ disc →
    ∀ g : DiskField, ∃ J, shape p (r, g) J ∧ (banks p (r, g) = J → ∃ d : ConeCollision, d.record p (r, g) ∧ Rt p d ∧ glued d p (r, g)) := by
  intro p hF r hS hr E W X R Y Z q V hO hR hf hdisc g
  have h : Pair p.K (p.r = p.a₀) r (r.rest (T p r)) (T p r) E W X R Y Z q V := ⟨hO, hR, hf⟩
  obtain ⟨n, n1, n2, n3⟩ := h.exists_n
  have hn : AtFoot E W q n := ⟨n1, n2, n3⟩
  obtain ⟨θ, hk, k1, k2⟩ := h.exists_two'
  have hw : Whole r := ⟨hS.life, hS.valid, hS.zero, hS.cont⟩
  have hsh := h.shapeJ hn hk hw hS.gen hr hS.seed p rfl g
  refine ⟨join E Z W n, hsh, fun hB => ?_⟩
  obtain ⟨Q, hQ, q1, q2⟩ := h.exists_mid hk k1 hn
  obtain ⟨m1, m2⟩ := h.time_mid hk k1
  have hlift := (h.liftA hk hn hw hS.gen hr hS.seed p g).1
  have hb := h.bkA hk hn
  have hth : (N72_3Fin.whole X Y E).through {E (realPt 0)} = X := by
    show (N72_3Fin.whole X Y E).part 0 (ft (N72_3Fin.whole X Y E) (E (realPt 0))) = X
    rw [m1, k1]
  have hinv0 : r.inv (T p r) 0 = 0 := radialInv_zero (hS.cont.comp continuous_real_toNNReal).continuousOn
  let d : ConeCollision := ⟨T p r, Q, V, Z.disks, q, chartAt r (T p r), proj r (T p r), E, Z, W, (linePiece 0 (-1)).map E, R, Y,
    coverFill X.trace, r.rest (T p r), r.rechart (p.circular.strength p.K) (chi p.K) (-p.b) (T p r) g⟩
  have hstart : d.lap.start = E (realPt 0) := h.lapE.1
  have hthr : (p.lift (r, g)).through {d.lap.start} = X := by rw [hlift, hstart, hth]
  refine ⟨d, ?_, hR, ?_⟩
  rotate_left
  · have o1 := h.mapF .left
    have o2 := h.mapF .right
    have hl1 : ((Z .left).map E).finish = E (realPt 0) := o1.2.1.trans (congrArg E hR.endL)
    have hl2 : ((Z .right).map E).finish = E (realPt q) := o2.2.1.trans (congrArg E hR.endR)
    have hsL : ((linePiece 0 (-1)).map E).Simple := by
      have h1 := N59_1Fin.line_simple (x := 0) (y := -1) (by norm_num)
      have h2 : (linePiece 0 (-1)).trace ⊆ closure half := by rw [Pair.lapF.1]; rintro _ ⟨y, -, rfl⟩; exact real_cl y
      obtain ⟨χ, T⟩ := Trk.of_map h1.1 (h.Ec.mono h2) (h.old.inj.mono h2)
      intro u hu v hv huv
      obtain ⟨u', hu', rfl⟩ := T.surj hu
      obtain ⟨v', hv', rfl⟩ := T.surj hv
      rw [T.run _ hu', T.run _ hv'] at huv
      rw [h1.1 hu' hv' (h.old.inj (h2 (run_mem _ hu')) (h2 (run_mem _ hv')) huv)]
    have hqL : E (realPt q) ∈ ((linePiece 0 (-1)).map E).trace := by
      rw [h.lapE.2.2]; exact ⟨_, ⟨q, ⟨h.q1.le, h.q0.le⟩, rfl⟩, rfl⟩
    have hWs : (((linePiece 0 (-1)).map E).join R).Simple := hO.right ▸ (h.hW.1 .right).1
    have hsp := tail_split (hO.joint.trans h.lapE.2.1.symm).symm hWs hsL (Pair.nI hn) (by rw [← hO.right]; exact n2) hqL
    refine ⟨o2.1.trans hO.pole, o1.1.trans hO.pole, hl2, hl1.trans hstart.symm, hl1.trans (h.W0 .left).symm, ?_, ?_, ⟨hqL, hf⟩, hdisc, ?_, ?_⟩
    · rw [hB]
      show ((Z .right).map E).join ((W .right).part n 1) = _
      rw [hO.right, hsp]
    · rw [hB]; rfl
    · rw [hB]
      intro a ha b hb e1
      exact hsh.2.2.2.2.1 ha hb (by rw [cov_dil, ← cone_eq]; exact congrArg (dilation (-1)) e1)
    · rw [hB]; exact hsh.2.2.1.1.2.2.2.2.2.2.1
  refine ⟨⟨?_, ?_, ?_, ?_, rfl, hO.chart, hF.2.1, hF.2.2, ?_, ?_, rfl, hO.ext, hO.pole, hO.sub, hO.cover, hR.start, hR.finish, hR.sub, rfl, ?_,
    hO.right, ?_, ?_, ?_, rfl, rfl, ?_⟩, ⟨hR.foot, hR.endR, hR.endL, hR.walls, h.V_disk, ?_, hR.enter, hR.base, ?_, h.lap_piece, rfl, hR.order, hR.line,
    hR.dense, fun s u hu h1 => (hR.real s u hu h1).imp (fun ⟨j, h2, h3⟩ => ⟨j, h2, hu, h3⟩) id⟩, fun C hC => ?_, fun B hBd hpr => ?_⟩
  · exact ENNReal.coe_toNNReal hS.fuse.ne
  · show Q ∈ (banks p (r, g)).disks
    rw [hB]; exact hQ
  · refine ⟨θ, ?_, ?_, ?_, ?_⟩
    · rw [hlift]; exact ⟨q1, q2⟩
    · rw [hlift, hstart]; exact m2
    · rw [hthr, hlift]; exact k1
    · rw [hlift]; exact k2
  · rw [hthr]; exact hO.lift
  · show pt (r.inv (T p r) (cis (r.W (T p r)) * 1)) = _
    rw [mul_one]; rfl
  · show pt (r.inv (T p r) (cis (r.W (T p r)) * 0)) = _
    rw [mul_zero, hinv0]
  · rw [hstart, show d.lap.finish = E (realPt (-1)) from h.lapE.2.1]
    exact fun e1 => by have := real_inj (hO.inj (real_cl _) (real_cl _) e1); norm_num at this
  · exact hO.joint.trans h.lapE.2.1.symm
  · rw [hthr]; exact hO.enc
  · show coverFill X.trace = coverFill _
    rw [hthr]
  · have h1 := hR.path
    rw [show (r.rest (T p r)).W 0 = r.W (T p r) by show r.W (T p r + 0) = _; rw [add_zero]] at h1
    exact h1
  · obtain ⟨f, hf, -⟩ := h.V_disk.2.2.2; exact ⟨_, N15_7Fin.chart_exchange hf⟩
  · show E (realPt q) ∈ ((linePiece 0 (-1)).map E).trace
    rw [h.lapE.2.2]; exact ⟨_, ⟨q, ⟨h.q1.le, h.q0.le⟩, rfl⟩, rfl⟩
  · refine ⟨C.image E, ?_, ?_, rfl⟩
    · rw [hB]; exact h.img_disk hk hn hC
    · rw [hlift]
      have h1 := h.con_offX hC.1
      exact hb.free hQ (h.con_new hn hC.1) (q1.trans (hk.ft_new (hk.subY (h.wall_Y .left hC.1.1)) h1))
  · rw [hB] at hBd
    rw [hlift] at hpr
    have h1 : B.enter ∉ X.trace := fun h2 => absurd ((hk.ft_old h2).2) (not_le.2 (q2.trans_le hpr))
    obtain ⟨C, hC, e1⟩ := h.new_kind hk hn hBd h1
    exact ⟨C, hC, by rw [e1]; rfl⟩

open MeasureTheory ProbabilityTheory InteractingSLE in
open IGBlueprint.Lib.N21_1Pair in
open IGBlueprint.Lib.N47_2Fin (pathF path_def) in
open scoped Real Classical in
/-- The other collision. -/
theorem reflectS (hs : SoundStep) (hu : UniqStep)
    (hL : ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → HitS p r) :
    ∀ p, Fit p → ∀ᵐ r ∂rad p, (∀ i : (markedWord p).Idx, r.gap (markedWord p) i (T p r) = fullTurn) →
      ∀ g₀ : DiskField, shape p (r, g₀) (banks p (r, g₀)) ∧ oriented p (r, g₀) fun q y => ∃ d : ConeCollision, d.record q y ∧ Rt q d ∧ glued d q y := by
  intro p hp
  have hq := fit_rfl hp
  have hm := (measurable_mirN (markedWord p).data.length).aemeasurable (μ := rad p)
  have h1 := hL _ hq
  have h2 := hs _ hq
  rw [← mir_rad hp] at h1 h2
  filter_upwards [ae_of_ae_map hm h1, ae_of_ae_map hm h2, hs p hp, ae_frozen hp ((hs p hp).mono fun r h => h.life)] with r a1 a2 a3 a4 hg g₀
  have e := rev_eq a4
  have hw : Whole r := ⟨a3.life, a3.valid, a3.zero, a3.cont⟩
  have hw' : Whole (mirN (markedWord p).data.length r) := ⟨a2.life, a2.valid, a2.zero, a2.cont⟩
  obtain ⟨g, hg'⟩ := exists_field g₀ (3*period (dual p.K)/2)
  have hf : (mirN (markedWord p).data.length r).fullFusion (markedWord (reflected p)) (T p r) := (full_mir _).2 hg
  obtain ⟨J, hJ, hd⟩ := a1 (by rw [T_mir]; exact hf) g
  obtain ⟨l1, l2, l3⟩ := lift_spec hw a3.gen a3.seed p g₀
  obtain ⟨m1, m2, m3⟩ := lift_spec hw' a2.gen a2.seed (reflected p) g
  have hl : (reflected p).lift (mirN (markedWord p).data.length r, g) = (p.lift (r, g₀)).map mirror := by
    refine (m3 _ ?_).symm
    rw [path_mir hw]; exact lift_flip l1
  have hl' : p.lift (r, g₀) = ((reflected p).lift (mirN (markedWord p).data.length r, g)).map mirror := by
    rw [hl, N73_1Fin.map_map_univ _ N3_2.continuous_mirror N3_2.continuous_mirror]
    exact (N60_4Fin.map_self fun x _ => M_M x).symm
  have hJ' : shape (reflected p) (mirN (markedWord p).data.length r, g) (banks (reflected p) (mirN (markedWord p).data.length r, g)) :=
    Classical.epsilon_spec (p := shape (reflected p) (mirN (markedWord p).data.length r, g)) ⟨J, hJ⟩
  have hB : shape p (r, g₀) (flipB (banks (reflected p) (mirN (markedWord p).data.length r, g))) := by
    refine ⟨l1, l2, ?_⟩
    rw [hl']; exact occ_flip rfl hJ'.2.2
  have hB' : banks p (r, g₀) = flipB (banks (reflected p) (mirN (markedWord p).data.length r, g)) :=
    hu p _ _ _ (Classical.epsilon_spec (p := shape p (r, g₀)) ⟨_, hB⟩) hB
  refine ⟨Classical.epsilon_spec (p := shape p (r, g₀)) ⟨_, hB⟩, Or.inr ⟨hg, g, hg', ?_⟩⟩
  show (reflected p).good ∧ _
  rw [e]
  refine ⟨hq.1, T_mir, hf, hl, fun s => ?_, hd⟩
  rw [hB']
  show _ = ((banks (reflected p) _ s.opp.opp).map mirror).map mirror
  rw [N73_1Fin.map_map_univ _ N3_2.continuous_mirror N3_2.continuous_mirror]
  refine Eq.trans ?_ (N60_4Fin.map_self fun x _ => M_M x).symm
  cases s <;> rfl

open MeasureTheory in
/-- **72.3 with the band from the root, the shape of the banks and the sides.** -/
theorem seamed (h42 : N72_2Fin.Open42_2L) (h72 : Used72_2) (h1 : OldStep) (h2 : RootStep) : ∀ p, Fit p →
    ∀ᵐ x ∂markedLaw p, shape p x (banks p x) ∧ oriented p x fun q y => ∃ d : ConeCollision, d.record q y ∧ Rt q d ∧ glued d q y := by
  intro p hF
  have s2 := soundStep_of h72
  have hL : ∀ p, Fit p → ∀ᵐ r ∂rad p, r.fullFusion (markedWord p) (T p r) → HitS p r := by
    intro p hp
    filter_upwards [s2 p hp, meetD h42 h2 s2 h1 p hp, resumeStep_of h72 p hp] with r h1 h2 h3 hf g
    obtain ⟨E, W, X, R, Y, Z, q, V, a, b, c, c'⟩ := h2 hf
    obtain ⟨J, hJ, h4⟩ := glueS p hp r h1 h3 E W X R Y Z q V a b c c' g
    exact ⟨J, hJ, h4 (uniqStep p _ _ _ (Classical.epsilon_spec (p := shape p (r, g)) ⟨J, hJ⟩) hJ)⟩
  have key : ∀ᵐ r ∂rad p, ∀ g : DiskField, shape p (r, g) (banks p (r, g)) ∧ oriented p (r, g) fun q y => ∃ d : ConeCollision, d.record q y ∧ Rt q d ∧ glued d q y := by
    filter_upwards [s2 p hF, hL p hF, reflectS s2 uniqStep hL p hF] with r h1 h2 h3 g
    rcases h1.time with h4 | h4
    · obtain ⟨J, hJ, h5⟩ := h2 h4 g
      exact ⟨Classical.epsilon_spec (p := shape p (r, g)) ⟨J, hJ⟩, Or.inl ⟨h4, h5⟩⟩
    · exact ⟨(h3 h4 g).1, (h3 h4 g).2⟩
  filter_upwards [pairStep p hF _ key] with x hx
  exact hx x.2

end IGBlueprint.Lib.N72_6Fin
