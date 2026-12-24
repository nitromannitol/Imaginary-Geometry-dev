import IGBlueprint.Lib.N11_4ShgHed
import IGBlueprint.Lib.N11_4ShgCar

/-! # Node 11.4, the rule of a walk: the pieces of the path after the first gate

`head_free`: `Head` at an end without a box. `way_pieces`: whatever path `m` follows the first gate, the pieces of `way u m` up to this gate are `u`, and the arc
is `m` up to the far gate. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Shg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdn IGBlueprint.Lib.N11_4Sdj
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Ref Env see)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd Under)
open IGBlueprint.Lib.N11_4Sdp (goodV resX resY)
open IGBlueprint.Lib.N12_2Fin (tip)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {n : ℕ} {B Dm : ℝ} {G : Set (Curve × Curve)} {w : View → Wall} {φ : View → SphereMap} {f : View × Sph → Sph}
  {y : Env} {Y : Curve} {u : Curve × Curve} {K : Ref → Curve}

theorem seg_part_simple {F : ℝ → Sph} (hF : ContinuousOn F I) (iF : InjOn F I) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (h : a < b) : (seg F a b).Simple := by
  refine N11_3Fin.simple_ofFun (seg_cont hF ha hb) fun u hu v hv e => ?_
  have h1 := iF (mid_mem ha hb hu) (mid_mem ha hb hv) e
  exact mul_left_cancel₀ (sub_ne_zero.2 h.ne') (add_left_cancel h1)

theorem head_free (T : N11_4Sch.Site Φ Dm) (X : Fam Φ n B G w φ f) (hK : RecOK Φ G K) (hy : y ∈ envS Φ G w φ) (hb : ¬N11_4Sde.Boxed Φ.i Φ.a Φ.u) :
    Head Φ (resY Φ.i y.1) y.2 ∧ ∃ r, 0 ≤ r ∧ fp (sd Φ) (φ y.1) r ∈ Φ.W Φ.a ∧ (∀ q, 0 ≤ q → q < r → fp (sd Φ) (φ y.1) q ∉ Φ.W Φ.a) ∧
      y.2.2.join y.2.1 = leg (sd Φ) (φ y.1) 0 r := by
  have gy : y.1 ∈ goodV Φ G := hy.1
  obtain ⟨r, h0, hw, hoff, hf⟩ := hy.2.2 hb
  have L := lane_of gy.1.1 (X.bed _ gy).1.bed
  have hr : 0 < r := by
    rcases h0.eq_or_lt with h | h
    · subst h
      have e : fp (sd Φ) (φ y.1) 0 = tip Φ.a := by
        unfold fp; rw [mul_zero, N7_3Fin.realPt_zero, L.base]; exact turn_zero _
      exact absurd (e ▸ hw) (N11_4Ssa.tip_W T.geo _)
    · exact h
  obtain ⟨l1, l2, l3⟩ := leg_facts (sd Φ) L.chart.2 0 r
  have l3 := l3 h0
  have sc : (leg (sd Φ) (φ y.1) 0 r).Simple := leg_simple L.chart.2 L.inj hr
  set c := leg (sd Φ) (φ y.1) 0 r with hc
  have c1 : c.run 1 ∈ Φ.W Φ.a := by rw [show c.run 1 = fp (sd Φ) (φ y.1) r from l2]; exact hw
  have c2 : ∀ s ∈ I, s < 1 → c.run s ∉ Φ.W Φ.a := fun s hs hlt hz => by
    have h1 : c.run s ∈ c.trace := mem_image_of_mem _ hs
    rw [l3] at h1
    obtain ⟨q, hq, e⟩ := h1
    have e2 : q = r := le_antisymm hq.2 (not_lt.1 fun h => hoff q hq.1 h (by rw [e]; exact hz))
    exact hlt.ne (sc hs I1 (by rw [← e, e2]; exact l2.symm))
  have pc : Φ.path c = c := (path_eq T.geo I1 c1 c2).trans (seg_run c).symm
  obtain ⟨σ, τ, H⟩ := N11_4Ssa.cut_front T.geo hf
  have ec : y.2.2.join y.2.1 = c := H.head.trans (H.path.symm.trans pc)
  -- the times of the flank
  obtain ⟨θ, β, K₀, -⟩ := hK.trk y gy
  obtain ⟨g, P⟩ := par_at X gy
  have F := flk gy.2.1
  obtain ⟨ω, hω, a1, a2, a3⟩ := K₀.hit hb
  have ωI := mem_I K₀.memθ K₀.memβ hω
  have eω : g r = ω := by
    obtain ⟨r', hr', er⟩ := P.onto ω ⟨ωI.1, hω.2.trans_lt K₀.hi⟩
    have h3 : r ≤ r' := not_lt.1 fun h => hoff r' hr' h (by rw [← (P.at_ r' hr').2, er]; exact a1)
    have h4 : ω ≤ g r := not_lt.1 fun h => a2 _ (P.mem h0) h (by rw [(P.at_ r h0).2]; exact hw)
    exact le_antisymm ((P.mono.monotoneOn h0 hr' h3).trans_eq er) h4
  have tr : ∀ p ∈ c.trace, ∃ v ∈ Icc 0 ω, fh Φ (resY Φ.i y.1) v = p := fun p hp => by
    rw [l3] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨g q, ⟨(P.mem hq.1).1, eω ▸ P.mono.monotoneOn hq.1 h0 hq.2⟩, (P.at_ q hq.1).2⟩
  have near : c.trace ⊆ wnd Φ Φ.a := fun p hp => by obtain ⟨v, hv, rfl⟩ := tr p hp; exact a3 v hv
  have ω0 : 0 < ω := by
    rcases ωI.1.eq_or_lt with h | h
    · rw [← h, F.zero] at a1; exact absurd a1 (N11_4Ssa.tip_W T.geo _)
    · exact h
  refine ⟨?_, r, h0, hw, hoff, ec⟩
  refine ⟨ec ▸ sc, H.link, H.fin'.trans H.fin.symm, ec ▸ ⟨?_, fun h => absurd h hb, fun hf' => ?_, fun ht => ?_⟩, ec ▸ hf, ec ▸ pc, ec ▸ c1, ec ▸ c2, ec ▸ near⟩
  · rw [pc]; exact c1
  · rw [pc]
    intro p hp
    obtain ⟨v, hv, rfl⟩ := tr p hp
    have h1 : fh Φ (resY Φ.i y.1) v ∈ wal Φ (resY Φ.i y.1) := F.img ▸ mem_image_of_mem _ (mem_I I0 ωI hv)
    refine ((N11_4Sha.ray_wal gy.2.1 (e := Φ.a) fun hi => ?_).subset ⟨h1, a3 v hv⟩).1
    unfold Flat at hf'; rw [hi] at hf'; exact le_of_eq hf'
  · rw [pc, (tail_a T.geo ht.1 gy.2.1 ωI a1 a2).1]
    have hE := seg_ends F.cont I0 ωI
    refine N9_4Fin.simple_eq sc (seg_part_simple F.cont F.inj I0 ωI ω0) ?_ ?_ ?_
    · ext p
      rw [seg_mem F.cont I0 ωI ω0.le]
      refine ⟨tr p, ?_⟩
      rintro ⟨v, hv, rfl⟩
      obtain ⟨q, hq, eq⟩ := P.onto v ⟨hv.1, (hv.2.trans hω.2).trans_lt K₀.hi⟩
      rw [l3]
      exact ⟨q, ⟨hq, (P.mono.le_iff_le hq h0).1 (by rw [eq, eω]; exact hv.2)⟩, by rw [← (P.at_ q hq).2, eq]⟩
    · rw [hE.1, l1, ← (P.at_ 0 le_rfl).2]
      congr 1
      have := (P.at_ 0 le_rfl).2
      have e0 : fp (sd Φ) (φ y.1) 0 = tip Φ.a := by
        unfold fp; rw [mul_zero, N7_3Fin.realPt_zero, L.base]; exact turn_zero _
      exact F.inj (P.mem le_rfl) I0 (by rw [this, e0, F.zero])
    · rw [hE.2, l2, ← (P.at_ r h0).2, eω]

/-- The path after the first gate as one path. -/
theorem join_seg {c m : Curve} (h : c.finish = m.start) : ∃ F : ℝ → Sph, ContinuousOn F I ∧ c.join m = seg F 0 1 ∧ seg F 0 (1/2) = c ∧ seg F (1/2) 1 = m ∧
    (∀ s ∈ I, F (s / 2) = c.run s) := by
  have a1 : ∀ s ∈ I, N1_1J.joinF c m (s / 2) = c.run s := fun s hs => by
    unfold N1_1J.joinF
    rw [ite_eq_left (by linarith [hs.2])]; congr 1; ring
  refine ⟨N1_1J.joinF c m, (N1_1J.continuous_joinF h).continuousOn, by rw [seg_all]; rfl, ?_, ?_, a1⟩
  · conv_rhs => rw [← N42_1Fin.ofFun_run c]
    refine N5_2.ofFun_congr fun s hs => ?_
    rw [← a1 s hs]; congr 1; ring
  · conv_rhs => rw [← N42_1Fin.ofFun_run m]
    refine N5_2.ofFun_congr fun s hs => ?_
    unfold N1_1J.joinF
    rcases hs.1.eq_or_lt with h0 | h0
    · subst h0
      rw [ite_eq_left (by norm_num)]
      refine Eq.trans ?_ h
      show c.run _ = c.run 1
      congr 1; norm_num
    · rw [ite_eq_right (by linarith)]; congr 1; ring

/-- **The pieces of the path.** -/
theorem way_pieces (G₀ : Geo Φ) (H : Head Φ Y u) {m : Curve} (hm : m.start = u.1.finish) :
    Φ.path (way u m) = u.2.join u.1 ∧ Φ.front (way u m) = u ∧ Φ.arc (way u m) = m.through (Φ.V Φ.b) ∧ Φ.Dep Y (way u m) := by
  obtain ⟨F, cF, e1, e2, e3, e4⟩ := join_seg (c := u.2.join u.1) (m := m) (H.fin.trans hm.symm)
  have hI : (1/2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have ep : Φ.path (way u m) = u.2.join u.1 := by
    show ((u.2.join u.1).join m).through (Φ.W Φ.a) = _
    have h1 : ∀ t ∈ I, t < 1/2 → F t ∉ Φ.W Φ.a := fun t ht hlt hz => by
      refine H.off_w (2 * t) ⟨by linarith [ht.1], by linarith⟩ (by linarith) ?_
      rw [← e4 (2 * t) ⟨by linarith [ht.1], by linarith⟩, mul_div_cancel_left₀ t two_ne_zero]; exact hz
    have h2 : F (1/2) ∈ Φ.W Φ.a := by rw [e4 1 I1]; exact H.at_w
    rw [e1, show (seg F 0 1).through (Φ.W Φ.a) = seg F 0 (1/2) from hit_up cF I0 I1 hI (G₀.W_closed _) (fun t ht _ hlt => h1 t ht hlt) h2, e2]
  have ef : Φ.front (way u m) = u := by
    refine Eq.trans ?_ H.front
    unfold Strand.front Strand.cross Strand.out
    rw [ep, H.path]
  have ea : (way u m).after (Φ.path (way u m)) = m := by
    rw [ep]; show ((u.2.join u.1).join m).after _ = m
    conv_lhs => rw [e1, ← e2]
    rw [rest_up cF I0 I1 hI, e3]
  refine ⟨ep, ef, by unfold Strand.arc; rw [ea], ?_⟩
  have D := H.dep
  exact ⟨by rw [ep, ← H.path]; exact D.hit, fun h => by rw [ep, ← H.path]; exact D.boxed h, fun h => by rw [ep, ← H.path]; exact D.flat h,
    fun h => by rw [ep, ← H.path]; exact D.twin h⟩

end IGBlueprint.Lib.N11_4Shg
