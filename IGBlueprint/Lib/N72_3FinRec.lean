import IGBlueprint.Lib.N72_3FinOcc
import IGBlueprint.Lib.N53_2FinCrv

/-!
# Node 72.3: the record of the collision (`GlueStep`)

`exists_mid`: the joined disk; its inside contains the time of the collision. `lap_piece`: the unused part of the lap. `glueStep : GlueStep`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N72_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem first_run prec_iff Whole)
open IGBlueprint.Lib.N60_4Fin (ft Bk ft_inj ft_mem)
open IGBlueprint.Lib.N64_8Fin (Bas once_of)
open IGBlueprint.Lib.N64_5Fin

local notation "I" => unitInterval

theorem ft_simple {A : Curve} (hA : A.Simple) {s : ℝ} (hs : s ∈ I) : ft A (A.run s) = s :=
  hA (ft_mem _ _) hs (first_run (run_mem A hs))

namespace Pair

variable {K : ℝ} {e : Prop} {r r' : Radial} {t : ℝ≥0} {E : SphereMap} {W : BankPair} {X R Y : Curve} {Z : BankPair} {q n θ s v : ℝ} {V C : Chamber}
  {x y z w : Sph} (h : Pair K e r r' t E W X R Y Z q V)
include h

/-- The unused part of the lap. -/
theorem lap_piece : (linePiece (-1) q).map E = (((linePiece 0 (-1)).map E).between (E (realPt q)) ((linePiece 0 (-1)).map E).finish).rev := by
  have hG : ∀ a b : ℝ, ContinuousOn (fun u : ℝ => realPt (a + u * (b - a))) I := fun a b =>
    (OnePoint.continuous_coe.comp (Complex.continuous_ofReal.comp (by fun_prop))).continuousOn
  have hE : ∀ a b : ℝ, ContinuousOn (fun u : ℝ => E (realPt (a + u * (b - a)))) I := fun a b => h.Ec.comp (hG a b) fun u _ => real_cl _
  have e1 : ∀ a b : ℝ, (linePiece a b).map E = Curve.ofFun fun u => E (realPt (a + u * (b - a))) := fun a b => N62_7Fin.map_ofFun (hG a b) (hE a b)
  have hs : ((linePiece 0 (-1)).map E).Simple := by
    have h1 := N59_1Fin.line_simple (x := 0) (y := -1) (by norm_num)
    have h2 : (linePiece 0 (-1)).trace ⊆ closure half := by rw [lapF.1]; rintro _ ⟨y, -, rfl⟩; exact real_cl y
    obtain ⟨χ, T⟩ := Trk.of_map h1.1 (h.Ec.mono h2) (h.old.inj.mono h2)
    intro u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := T.surj hu
    obtain ⟨v', hv', rfl⟩ := T.surj hv
    rw [T.run _ hu', T.run _ hv'] at huv
    rw [h1.1 hu' hv' (h.old.inj (h2 (run_mem _ hu')) (h2 (run_mem _ hv')) huv)]
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked (hE 0 (-1))
  have hψ : N62_7Fin.Clocked (fun u => E (realPt (0 + u * (-1 - 0)))) ψ := hψ
  have hq : -q ∈ I := ⟨by linarith [h.q0], by linarith [h.q1]⟩
  have r1 : ((linePiece 0 (-1)).map E).run (ψ (-q)) = E (realPt q) := ((congrArg (fun C : Curve => C.run _) (e1 0 (-1))).trans (hψ.run _ hq)).trans (by congr 2; ring)
  have f1 : ft ((linePiece 0 (-1)).map E) (E (realPt q)) = ψ (-q) := by rw [← r1]; exact ft_simple hs (hψ.maps hq)
  have f2 : ft ((linePiece 0 (-1)).map E) ((linePiece 0 (-1)).map E).finish = ψ 1 := by rw [hψ.one]; exact ft_simple hs mem1
  have hsub : Icc (-q) 1 ⊆ I := Icc_subset_Icc hq.1 le_rfl
  have h3 := N47_2Fin.part_of (d := (linePiece 0 (-1)).map E) hq.2 (hψ.cont.mono hsub) (hψ.mono.mono hsub) fun u hu =>
    (congrArg (fun C : Curve => C.run _) (e1 0 (-1))).trans (hψ.run u (hsub hu))
  show _ = (((linePiece 0 (-1)).map E).part (ft _ _) (ft _ _)).rev
  rw [f1, f2, h3, N53_2Fin.rev_fun, e1]
  · refine N1_2.ofFun_congr fun u _ => ?_
    congr 2; ring
  · refine (hE 0 (-1)).comp (f := fun s : ℝ => -q + (1 - -q) * s) (by fun_prop) fun u hu => ?_
    have h4 := h.q1
    have h5 := mul_le_mul_of_nonneg_left hu.2 (show (0:ℝ) ≤ 1 + q by linarith)
    have h6 := mul_nonneg (show (0:ℝ) ≤ 1 + q by linarith) hu.1
    exact ⟨by linarith [h.q0], by linarith⟩

section
variable (hk : Two (whole X Y E) X Y E θ) (hp1 : (whole X Y E).part 0 θ = X)
include hk hp1

/-- The time of the collision is the first visit of its point. -/
theorem time_mid : ft (whole X Y E) (E (realPt 0)) = θ ∧ (whole X Y E).run θ = E (realPt 0) := by
  have hθ : θ ∈ I := ⟨hk.mem.1.le, hk.mem.2.le⟩
  have e1 : (whole X Y E).run θ = E (realPt 0) := by
    rw [← h.old.finish, ← congrArg Curve.finish hp1, N60_4Fin.part_finish]
  refine ⟨?_, e1⟩
  have hc : E (realPt 0) ∈ W.contacts := ⟨h.W0 .left ▸ run_mem _ mem0, h.W0 .right ▸ run_mem _ mem0⟩
  have hX : E (realPt 0) ∈ X.trace := h.bank_X _ hc.1
  have h1 : (1 : ℝ) = ft X (E (realPt 0)) := by
    have := once_of h.hW mem1 (show X.run 1 ∈ W.contacts by rw [show X.run 1 = E (realPt 0) from h.old.finish]; exact hc)
    rwa [show X.run 1 = E (realPt 0) from h.old.finish] at this
  obtain ⟨h2, h3⟩ := hk.ft_old hX
  refine le_antisymm h3 ?_
  obtain ⟨v, hv, ev, hi⟩ := hk.old_time ⟨h2, h3⟩
  rw [first_run (hk.subX hX)] at ev
  have h4 : (1 : ℝ) ≤ v := by rw [h1]; exact ((hi _ hX).1.1 le_rfl)
  obtain ⟨τ, r1⟩ := id hk.old
  have h5 := r1.first (hk.subX hX) ⟨h2, h3⟩
  have h6 : τ (ft (whole X Y E) (E (realPt 0))) = τ θ := by rw [r1.one]; exact h5.symm.trans h1.symm
  exact (r1.mono.injOn ⟨h2, h3⟩ ⟨hk.mem.1.le, le_rfl⟩ h6).ge

variable (hn : AtFoot E W q n)
include hn

/-- **The joined disk.** -/
theorem exists_mid : ∃ Q ∈ (join E Z W n).disks, ft (whole X Y E) Q.enter < θ ∧ θ < ft (whole X Y E) Q.leave := by
  have hL : E (realPt 0) ∈ (join E Z W n .left).trace := by
    rw [(h.J_facts hn).2.1, ← h.W0 .left]; exact Or.inr (run_mem _ mem0)
  have hc : E (realPt 0) ∉ (join E Z W n).contacts := fun h1 => by
    have h2 := h1.2
    rw [(h.J_facts hn).2.2] at h2
    rcases h2 with ⟨w, hw, e1⟩ | h2
    · exact h.z0 (h.old.inj (h.wall_cl _ hw) (real_cl 0) e1 ▸ hw)
    · exact h.q0.ne' (h.seg_tail hn ⟨h.q0.le, le_rfl⟩ h2)
  obtain ⟨Q, ⟨hQ, h1⟩, -⟩ := (h.basJ hk hn).edge .left _ ⟨hL, hc⟩
  have h2 := ((h.bkA hk hn).mem_edge hQ).1 h1
  rw [(h.time_mid hk hp1).1] at h2
  exact ⟨Q, hQ, h2.2⟩

end

end Pair

/-- **`GlueStep`.** -/
theorem glueStep : GlueStep := by
  intro p hF r hS hr E W X R Y Z q V hO hR hf g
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
  have hth : (whole X Y E).through {E (realPt 0)} = X := by
    show (whole X Y E).part 0 (ft (whole X Y E) (E (realPt 0))) = X
    rw [m1, k1]
  have hinv0 : r.inv (T p r) 0 = 0 := radialInv_zero (hS.cont.comp continuous_real_toNNReal).continuousOn
  let d : ConeCollision := ⟨T p r, Q, V, Z.disks, q, chartAt r (T p r), proj r (T p r), E, Z, W, (linePiece 0 (-1)).map E, R, Y,
    coverFill X.trace, r.rest (T p r), r.rechart (p.circular.strength p.K) (chi p.K) (-p.b) (T p r) g⟩
  have hstart : d.lap.start = E (realPt 0) := h.lapE.1
  have hthr : (p.lift (r, g)).through {d.lap.start} = X := by rw [hlift, hstart, hth]
  refine ⟨d, ⟨?_, ?_, ?_, ?_, rfl, hO.chart, hF.2.1, hF.2.2, ?_, ?_, rfl, hO.ext, hO.pole, hO.sub, hO.cover, hR.start, hR.finish, hR.sub, rfl, ?_,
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

end IGBlueprint.Lib.N72_3Fin
