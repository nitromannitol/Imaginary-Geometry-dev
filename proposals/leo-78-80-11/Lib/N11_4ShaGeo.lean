import IGBlueprint.Lib.N11_4ShaCur
import IGBlueprint.Lib.N11_4SdcDep
import IGBlueprint.Lib.N11_4CrlDep
import IGBlueprint.Lib.N11_4SsnPth
import IGBlueprint.Lib.N14_1FinTrcTrfRst
import IGBlueprint.Lib.N11_4RdmFlank
import IGBlueprint.Lib.N11_4GeoApart

/-! # Node 11.4, a state is ready: the lane and the path so far

`lane_sdp`, `ln_of`: the lane of the pass. `near_a`: the path up to the second gate of the first end stays in the window of this end (`path_near`, for a path which
is not a whole walk). `way_facts`: the path so far is this path and the way `m`. `way_wal`: at an end without a box it lies on the flank as far as the
window goes. -/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

noncomputable section

namespace IGBlueprint.Lib.N11_4Sha
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sch
open IGBlueprint.Lib.N11_4Sdm (wal rdg wnd core Way Sofar)
open IGBlueprint.Lib.N11_4Sdg (Cht BedOf sd)
open IGBlueprint.Lib.N11_4Sdj IGBlueprint.Lib.N11_3Fin IGBlueprint.Lib.N11_4Rdj IGBlueprint.Lib.N11_4Rdn
open IGBlueprint.Lib.N12_2Fin (tip ray_unique level_near)
open Strand (Based)

local notation "I" => unitInterval

variable {A : Scheme} {Φ : Strand A} {x y : Curve} {w : Wall} {φ : SphereMap} {u : Curve × Curve} {m c : Curve} {n : ℕ} {B : ℝ} {Dm : ℝ}

/-! ### The lane -/

theorem lane_sdp (hy : Before Φ y) (hx : Middle x) (b : BedOf Φ x y w φ) :
    N11_4Sdp.Lane Φ.a Φ.s (flk Φ x y Φ.s) x (N11_4Sdp.chartSide Φ.i Φ.s) φ (φ '' half) := by
  have e : flk Φ x y Φ.s = N11_4Sdp.eta Φ.i Φ.s y := by unfold flk; rw [ite_eq_left rfl]; rfl
  rw [e]
  rcases Bool.eq_false_or_eq_true Φ.i with hi | hi
  · obtain ⟨-, rfl⟩ := b.up hi
    exact N11_4Sca.lane₁ hi hx
  · obtain ⟨a, v, hB, -, rfl⟩ := b.down hi
    exact N11_4Sca.lane₂ hi hx hB (hy hi).1 (hy hi).2.1

theorem flk_wal (x y : Curve) : (flk Φ x y Φ.s).trace = wal Φ y := by unfold wal flk; rw [ite_eq_left rfl, ite_eq_left rfl]

theorem ln_of (hy : Before Φ y) (hx : Middle x) (b : BedOf Φ x y w φ) : Ln (sd Φ) φ (wal Φ y) x.openTrace := by
  have K := lane_sdp hy hx b
  have h1 := K.bank_wall
  have h2 := K.bank_mid
  have ot : ∀ c : Curve, c.openTrace ⊆ c.trace := fun c q hq => by rw [N7_4.trace_eq_ends_union_openTrace c]; exact Or.inr hq
  have hh : ∀ p ∈ half, φ p ∉ wal Φ y ∧ φ p ∉ x.openTrace := fun p hp => by
    obtain ⟨q, -, e⟩ := K.comp
    have h3 : φ p ∈ half \ ((flk Φ x y Φ.s).trace ∪ x.trace) := by
      refine connectedComponentIn_subset _ q ?_
      rw [← e]; exact mem_image_of_mem φ hp
    exact ⟨fun h => h3.2 (Or.inl (flk_wal x y ▸ h)), fun h => h3.2 (Or.inr (ot x h))⟩
  have ht : wal Φ y = φ '' (alongRay (sd Φ)).trace := by
    have h4 : ((alongRay (sd Φ)).map φ).trace = φ '' (alongRay (sd Φ)).trace :=
      N19_2.trace_map_eq (by rw [N10_7Fin.rim_trace]; exact N9_3Fin.rim_sub _) K.chart.2
    rw [← h4, ← flk_wal x y, ← out_tr Φ.a]
    exact congrArg Curve.trace K.wall.symm
  refine ⟨K.chart.2, K.inj, fun q hq => ?_, fun q hq => ?_, hh, ?_, ?_, ?_⟩
  · rw [← flk_wal x y]; exact ot _ (h1.subset (mem_image_of_mem φ ⟨q, hq, rfl⟩))
  · exact h2.subset (mem_image_of_mem φ ⟨q, hq, rfl⟩)
  · rw [← flk_wal x y]; exact K.apart
  · rw [ht, N10_7Fin.rim_trace]; exact mem_image_of_mem φ (Or.inl rfl)
  · rw [ht, N10_7Fin.rim_trace]; exact mem_image_of_mem φ (Or.inr (Or.inl rfl))

theorem dep_arr (Φ : Strand A) (t : Side) : departSide Φ.a t = arriveSide Φ.b t := by
  unfold Strand.a Strand.b endA endB
  cases Φ.i <;> cases t <;> rfl

theorem x_open {x : Curve} (hx : Middle x) {q : Sph} (h : q ∈ x.trace) : q = pt 0 ∨ q = pole ∨ q ∈ x.openTrace := by
  rcases N9_3Fin.trace_split x h with h | h | h
  · exact Or.inr (Or.inr h)
  · exact Or.inl (h.trans hx.1.1)
  · exact Or.inr (Or.inl (h.trans hx.1.2.1))

/-! ### The path up to the second gate -/

/-- As `path_near`, for a path from the first end which need not be a whole walk. -/
theorem near_a (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (hy : Before Φ y) (hs : c.Simple) (h0 : c.start = Φ.a.turn (pt 0)) (hh : c.trace ⊆ closure half)
    (hd : Φ.Dep y c) : (Φ.path c).trace ⊆ wnd Φ Φ.a := by
  show _ ⊆ Zn Φ Φ.a
  have cr := N11_3Fin.run_cont c
  have ic : InjOn c.run I := hs
  have L0 := G.pos
  obtain ⟨-, τ, -, -, hτ, -, e1, -⟩ := any_pieces G c
  have hW := hd.hit
  rw [e1, (seg_ends cr I0 hτ).2] at hW
  rcases states Φ.i Φ.a Φ.u with h | h | h
  · obtain ⟨-, h2⟩ := act_box h
    have hw : Φ.J₀.e.wallValue (Φ.J₀.p.wall Φ.s) ≠ 0 := by rw [B₀.at_, B₀.prof]; exact h2
    have O := tubeOK_edge B₀.ok hw
    have V := B₀.ok.models.edgeBox Φ.J₀.h Φ.s hw
    have f := hd.boxed h
    have ez : zoomEnd Φ.a (Φ.h Φ.a) (Φ.path c) = seg (fun u => zm Φ.a (Φ.h Φ.a) (c.run u)) 0 τ := by
      rw [e1]; exact zoom_seg Φ.a _ cr I0 hτ
    have zc := zcont Φ.a (Φ.h Φ.a) cr
    have n := N11_4Sdc.front_near V.box V.outer V.valid O f (by
      rw [ez]
      intro q hq
      obtain ⟨u, hu, rfl⟩ := (seg_mem zc I0 hτ hτ.1).1 hq
      exact N11_4GeoA.dil_half (hh ⟨u, mem_I I0 hτ hu, rfl⟩))
    rw [B₀.at_, B₀.len, ez] at n
    intro q hq
    rw [e1] at hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 hτ hτ.1).1 hq
    have := (zoom_mem_near Φ.a (Φ.h Φ.a) _ _).1 (n ((seg_mem zc I0 hτ hτ.1).2 ⟨u, hu, rfl⟩))
    exact N11_4Rdn.near_mono (by linarith) this
  · have f := hd.flat h
    rw [(V_flat (act_flat h)).2] at hW
    rw [e1] at f ⊢
    have h3 : ∀ v ∈ Icc 0 τ, c.run v ∈ closure Φ.s.physicalRay := fun v hv => f ((seg_mem cr I0 hτ hτ.1).2 ⟨v, hv, rfl⟩)
    intro q hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem cr I0 hτ hτ.1).1 hq
    by_cases h4 : c.run u ∈ Φ.a.near (Φ.h Φ.a)
    · exact N11_4Rdn.near_mono (by linarith) h4
    · obtain ⟨v, hv, h5⟩ := meets' cr (h0.trans (turn_zero Φ.a)) (mem_I I0 hτ hu) h4
      have h6 := ray_unique (h3 v ⟨hv.1, hv.2.trans hu.2⟩) (h3 τ ⟨hτ.1, le_rfl⟩) h5 hW
      have h8 : v = τ := ic (mem_I I0 hτ ⟨hv.1, hv.2.trans hu.2⟩) hτ h6
      rw [show u = τ from le_antisymm hu.2 (h8 ▸ hv.2)]
      exact level_near (by linarith) hW
  · have yr := N11_3Fin.run_cont y
    obtain ⟨θ, ω, T⟩ := end_times G.first first_before (first_test (hy h.1)) Φ.a
    have E := T.at_
    rw [show (fst₁ Φ).i = true from rfl] at E
    have yd : ContinuousOn (dir true Φ.a y.run) I := dir_cont yr
    have e2 : Φ.path (Φ.a.outward y) = seg (dir true Φ.a y.run) 0 ω := by
      have h7 : Φ.a.outward y = seg (dir true Φ.a y.run) 0 1 := out_chord (i := true) yr (seg_run y)
      unfold Strand.path
      rw [h7]
      have w1 := (V_twin h).2.1
      refine hit_up yd I0 I1 E.mem (G.W_closed Φ.a) (fun u hu _ h9 => ?_) ?_
      · rw [← w1]; exact E.w_off u hu h9
      · rw [← w1]; exact E.at_w
    rw [hd.twin h, e2]
    intro q hq
    obtain ⟨u, hu, rfl⟩ := (seg_mem yd I0 E.mem E.mem.1).1 hq
    exact E.near u hu

/-- The two parts of the path up to the gate. -/
theorem front_path (G : Geo Φ) (c : Curve) : (Φ.out c).join (Φ.cross c) = Φ.path c ∧ (Φ.cross c).finish = (Φ.path c).finish := by
  obtain ⟨σ, τ', β', hσ, hτ', -, e1, e2, e3, -, -⟩ := any_pieces G c
  have cr := N11_3Fin.run_cont c
  rw [e3, e2, e1]
  exact ⟨seg_join' cr I0 hτ' hσ, (seg_ends cr (mem_I I0 hτ' hσ) hτ').2.trans (seg_ends cr I0 hτ').2.symm⟩

/-- The path so far: the path up to the gate, and the way `m`. -/
theorem way_facts (G : Geo Φ) (hw : Way Φ x y u m) (hl : m.start = u.1.finish) :
    (way u m).trace = (Φ.path (way u m)).trace ∪ m.trace ∧ (way u m).finish = m.finish := by
  obtain ⟨h1, h2⟩ := front_path G (way u m)
  have e1 : Φ.cross (way u m) = u.1 := congrArg Prod.fst hw.front
  have e2 : Φ.out (way u m) = u.2 := congrArg Prod.snd hw.front
  rw [e1, e2] at h1
  rw [e1] at h2
  have hj : (u.2.join u.1).finish = m.start := by rw [h1, hl, h2]
  refine ⟨?_, N1_1.join_finish _ _ hj⟩
  rw [← h1]
  exact N7_3Fin.trace_join hj

/-- Off the window of the far end. -/
theorem wnd_dj (G : Geo Φ) : Disjoint (wnd Φ Φ.a) (wnd Φ Φ.b) := by
  have := G.dj Φ.a; rwa [show oth Φ.a = Φ.b from oth_A _] at this

theorem core_wnd (G : Geo Φ) : core Φ Φ.b ⊆ wnd Φ Φ.b := by
  refine N11_4Rdn.near_mono ?_
  have := G.pos
  split_ifs <;> linarith

/-- At an end without a box the path so far is on the flank, as far as the window goes. -/
theorem way_wal (G : Geo Φ) (B₀ : Based Φ.p Φ.L A Φ.a Φ.J₀) (hy : Before Φ y) (hw : Way Φ x y u m) (hh : (way u m).trace ⊆ closure half) (hl : m.start = u.1.finish)
    (hb : ¬Boxed Φ.i Φ.a Φ.u) (hS : Sofar Φ y u m) : (way u m).trace ∩ wnd Φ Φ.a ⊆ wal Φ y := by
  have hn := near_a G B₀ hy hw.simple hw.start hh hw.dep
  have two := (states Φ.i Φ.a Φ.u).resolve_left hb
  have flat : Flat Φ.i Φ.a Φ.u → ∀ q ∈ closure Φ.s.physicalRay, q ∈ wnd Φ Φ.a → q ∈ wal Φ y := fun hf q h1 h2 =>
    ((ray_wal hy fun hi => by unfold Flat at hf; rw [hi] at hf; exact le_of_eq hf).superset ⟨h1, h2⟩).1
  have twin : Twin Φ.i Φ.a Φ.u → ∀ q ∈ (Φ.a.outward y).trace, q ∈ wal Φ y := fun ht q h1 => by
    rw [wal_down ht.1]; rwa [out_tr] at h1
  rintro q ⟨hq, hz⟩
  rw [(way_facts G hw hl).1] at hq
  rcases hq with hq | hq
  · rcases two with h | h
    · exact flat h q (hw.dep.flat h hq) hz
    · refine twin h q ?_
      rw [hw.dep.twin h] at hq
      exact IGBlueprint.R11w.Rdm.through_sub _ _ hq
  · obtain ⟨d, h1, h2, h3, h4⟩ := hS.free hb
    rcases IGBlueprint.R11w.Crl.trace_prefix h1 hq with hq | hq
    swap
    · exact absurd hz (disjoint_left.1 h2 hq)
    rcases two with h | h
    · exact flat h q (h3 h hq) hz
    · refine twin h q ?_
      exact N14_1FinTrc.after_sub _ (G.W_closed Φ.a) (N11_1Rep.prefix_sub (h4 h) hq)

end IGBlueprint.Lib.N11_4Sha
