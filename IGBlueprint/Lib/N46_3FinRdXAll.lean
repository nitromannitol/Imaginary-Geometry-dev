import IGBlueprint.Lib.N46_3FinRdXNse
import IGBlueprint.Lib.N46_3FinGdXMov
import IGBlueprint.Lib.N46_3FinOut
import IGBlueprint.Lib.N46_3FinPth
import IGBlueprint.Lib.N53_1FinHEnd

/-!
# Node 46.3: `ReadStep`

**`readStep_of : Open46_1 → N44_3Fin.Statement → ReadStep`.** 46.1 gives the two arms at a visit; 44.3 gives the filling chord through `stp_ae`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_3Fin
open IGBlueprint.Lib.N46_2Fin (Sight Mean Grows)
open IGBlueprint.Lib.N40_2Rep (sector_q_lt)
open IGBlueprint.Lib.N40_3Fin (sigma_facts)
open IGBlueprint.Lib.N53_1Fin (Gl gl_ae lns_ae wall_lo wall_up hf_zero ln ang)

attribute [-instance] curveTopology

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {i : ℕ} {u : ℂ}

/-- What holds for almost every field, for the visits to the label `i`. -/
structure Fld1 (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i : ℕ) (g : WPField p.r) (u : ℂ) : Prop where
  geo : Geo K p z g
  seen : Seen K p z i g u
  vis : stripAtVisit K p u g.rep
  stp : ∃ l, Stp K p z g.rep l
  oc : Oc (wallLines p (sectorWalls p g.rep)).2.pos (deck 1 ∘ (wallLines p (sectorWalls p g.rep)).1.pos)
  one : ∀ s > 0, (regularArms p g.rep u).1.passage.localArc s
  two : ∀ s > 0, (regularArms p g.rep u).2.passage.localArc s
  ho : ∀ α, liftedSecants (Ioi 0) (regularArms p g.rep u).1.u α → ∃ n : ℤ, ∀ t > 0,
    Lbk p g.rep (psg (regularArms p g.rep u).1 α (-(period p.q / 4) + n * (2 * π * chi p.q))) t
  hu : ∀ α, liftedSecants (Ioi 0) (regularArms p g.rep u).2.u α → ∃ n : ℤ, ∀ t > 0,
    Lbk p g.rep (psg (regularArms p g.rep u).2 α (-(3 * period p.q / 4) + n * (2 * π * chi p.q))) t
  lo : ∃ a c, Gl p g.rep (π / 2) a c ∧ a.pos = (wallLines p (sectorWalls p g.rep)).1.pos
  up : ∃ a c, Gl p g.rep (3 * π / 2) a c ∧ a.pos = (wallLines p (sectorWalls p g.rep)).2.pos

/-- **The reading at one field.** -/
theorem Fld1.reads {g : WPField p.r} (F : Fld1 K p z i g u) (hz : z i = Complex.exp u) (hK : 8 ≤ K) (hp : p.sector K) {N : PlaneField}
    (hN : Grows (dom K p z i g) N) (hn : N62_1Fin.Good (N53_3Fin.noi (vz K p z i g) ((sight K p z).f i g - N))) : Reads K p z i N g := by
  obtain ⟨l, S⟩ := F.stp
  obtain ⟨θ, hR, hLe, E⟩ := S.run
  have V : Lft (wallLines p (sectorWalls p g.rep)).1 (wallLines p (sectorWalls p g.rep)).2 l (chd K (l.field p 0 g.rep)) (strp K p g) θ := ⟨S.ful, hR, hLe⟩
  have la := fun t ht => lnj_of (F.one t ht)
  have lb := fun t ht => lnj_of (F.two t ht)
  obtain ⟨t, O, P, hP⟩ := fpt_of S F.vis F.seen.one F.seen.two la lb
  obtain ⟨a₁, c₁, G1, e1⟩ := F.lo
  obtain ⟨a₂, c₂, G2, e2⟩ := F.up
  obtain ⟨α, β, A⟩ := arms_of P F.seen.one F.seen.two la (sigma_facts hp).1 G1 G2 e1 e2 F.ho F.hu
  have hd : (strp K p g).valid := F.geo.valid
  have hk : (strp K p g).clock := F.geo.clk
  have hf : (strp K p g).X ((strp K p g).phys (tm K p z i g)) = z i := hit F.seen.act
  have hfirst : ∀ s < (strp K p g).phys (tm K p z i g), (strp K p g).X s ≠ z i := fun s hs he => by
    obtain ⟨r, rfl⟩ := phys_surj hk s
    exact absurd (tm_le F.seen.act (s := r) he) (not_le.2 ((phys_mono hk).lt_iff_lt.1 hs))
  have ht : (strp K p g).phys (tm K p z i g) = t := by
    have e4 := thr_x E hf hfirst
    rw [hz] at e4
    exact pst_inj hd (e4.symm.trans (F.vis.2.1.trans hP))
  rw [← ht] at P
  obtain ⟨m1, m2⟩ := F.geo.marks
  refine reads_of hK hp F.geo hN.1 (read_one hK hp V F.oc m1 m2 P F.seen.one F.seen.two A F.seen.loop.1 (fun r hr e => ?_)
    (grow_shift (disk_vz F.geo) hN _) ?_)
  · rcases hr.lt_or_eq with h | h
    · exact absurd (e.trans hf) (hfirst r h)
    · exact h
  · rw [sec_sub]; exact hn

/-- **Step 4 of node 46.3.** -/
theorem _root_.IGBlueprint.Lib.N46_3Fin.readStep_of (H : Open46_1) (h44 : N44_3Fin.Statement) : ReadStep := by
  intro K p z hK hp hz hg hm hG i M hM hgr
  have E : Env K p z := ⟨hK, hp, hg, hm, hG⟩
  have hq := sector_q_lt hp
  have hgd := hp.2.2.1
  obtain ⟨-, -, h⟩ := H K p hK hp
  have a2 := ae_all_iff.2 fun m => ((h (z i) (hz.2 i)).1 (lab z i m) (lab_exp (hz.2 i) m)).2.2
  have a3 := ae_all_iff.2 fun m => arm_ae hgd hq (lab z i m) (period p.q / 4)
  have a4 := ae_all_iff.2 fun m => arm_ae hgd hq (lab z i m) (3 * period p.q / 4)
  have key : ∀ᵐ g ∂wpField p.r, g ∈ act K p z i → ∃ m, Fld1 K p z i g (lab z i m) := by
    filter_upwards [hg, seen_ae H hK hp hz hg, a2, a3, a4, stp_ae h44 hK hp z, out_ae hp hK, lns_ae hp, gl_ae hp (ang 0), gl_ae hp (ang (0 + 1))]
      with g g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 ha
    obtain ⟨m, hm⟩ := (g1 i).1 ha
    have L := g7 0
    have b1 := g8 0
    have b2 := g9 0
    rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero] at L b1 b2
    have w1 := wall_lo L 0
    have w2 := wall_up L 0
    rw [hf_zero] at w1 w2
    have x1 : ang 0 = π / 2 := by unfold ang; simp
    have x2 : ang (0 + 1) = 3 * π / 2 := by unfold ang; push_cast; ring
    rw [x1] at b1 w1
    rw [x2] at b2 w2
    exact ⟨m, g0, (g1 i).2 m hm, g2 m hm, g5, g6, (g3 m).1, (g4 m).1, (g3 m).2, (g4 m).2, ⟨_, _, b1, w1.symm⟩, ⟨_, _, b2, w2.symm⟩⟩
  filter_upwards [ae_restrict_of_ae key, ae_restrict_mem₀ (hG.event i), noise_at E hM, hgr] with g k1 k2 k3 k4
  obtain ⟨m, F⟩ := k1 k2
  exact F.reads (lab_exp (hz.2 i) m).symm hK hp k4 k3

end IGBlueprint.Lib.N46_3Fin.RdX
