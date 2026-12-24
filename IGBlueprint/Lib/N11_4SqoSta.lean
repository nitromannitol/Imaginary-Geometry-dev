import IGBlueprint.Lib.N11_4SqoStr
import IGBlueprint.Lib.N11_4SqoFrt
import IGBlueprint.Lib.N11_4SqqSea
import IGBlueprint.Lib.N11_4SsbOnc
import IGBlueprint.Lib.N11_4SqaLft
import IGBlueprint.Lib.N47_2FinPasClk

/-! # Node 11.4, `FitStep`: the state as a plane situation

`sit`: a state whose path misses the goal is a `Sit`, also an idle one. `mk_lr`: a gate in the domain with its rails off it lies in the chart with its rails on the line.
`rails_split`: the rails of the first and of the second arc. `sgn_x`, `sgn_w`: the side on which the middle and the flank are seen. -/

set_option autoImplicit false
open Set Filter Topology

noncomputable section

namespace IGBlueprint.Lib.N11_4Sqo
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Scw IGBlueprint.Lib.N11_4Sqg IGBlueprint.Lib.N11_4Sqn
open IGBlueprint.Lib.N11_4Sde IGBlueprint.Lib.N11_4Sda IGBlueprint.Lib.N11_4Sdm
open IGBlueprint.Lib.N11_4Sqq (Sit)
open IGBlueprint.Lib.N7_3Fin (realPt_mem realPt_zero)

/-! ### A gate in the chart -/

theorem mk_lr {f : SphereMap} {R : Region} (hf : Extended f half R) (hR : R ⊆ half) {g : ℂ → Sph} (gc : ContinuousOn g long) (gi : InjOn g long)
    (ins : ∀ p ∈ N11_4Scw.inner, g p ∈ R) (rl_ : ∀ p ∈ long, p.im = 0 ∨ p.im = 1 → g p ∉ R) (hp : ∀ p ∈ long, g p ≠ f pole) {e : ℝ} (he : e ∈ Ioc (0 : ℝ) 1)
    (hd : DifferentiableOn ℂ (value ∘ g ∘ N11_4.stretch e) (strp e)) : ∃ G p q, Lr f R g G p q := by
  obtain ⟨G, Gc, Gm, Gl, Ge⟩ := N11_4Sqa.exists_lift_long hf hR gc fun z hz => ins z (rect_inner hz)
  have Ge : ∀ z ∈ long, f (G z) = g z := Ge
  have Gi : InjOn G long := fun x hx y hy h => gi hx hy (by rw [← Ge x hx, ← Ge y hy, h])
  have up : ∀ z ∈ N11_4Scw.inner, G z ∈ half := fun z hz => by
    by_contra k
    exact N77_3Fin.Sup.ext_out hf (Gl hz.1) k (by rw [Ge z hz.1]; exact ins z hz)
  have ln : ∀ z ∈ long, z.im = 0 ∨ z.im = 1 → G z = realPt (value (G z)).re := fun z hz h => by
    have k : G z ∉ half := fun k => rl_ z hz h (by rw [← Ge z hz]; exact hf.1.2.2.1.mapsTo k)
    rcases N11_4Sqq.two_cases (Gl hz) k with k | ⟨r, k⟩
    · exact absurd (by rw [← Ge z hz, k]) (hp z hz)
    · rw [k]; rfl
  have lo : ∀ t ∈ Icc (-4 : ℝ) 4, G ⟨t, 0⟩ = realPt (value (G ⟨t, 0⟩)).re := fun t ht => ln _ ⟨abs_le.2 ht, le_rfl, zero_le_one⟩ (Or.inl rfl)
  have hi : ∀ t ∈ Icc (-4 : ℝ) 4, G ⟨t, 1⟩ = realPt (value (G ⟨t, 1⟩)).re := fun t ht => ln _ ⟨abs_le.2 ht, zero_le_one, le_rfl⟩ (Or.inr rfl)
  have cf := lift_conf hf hR up (fun z hz => Ge z hz.1) he.1 hd
  exact ⟨G, fun t => (value (G ⟨t, 0⟩)).re, fun t => (value (G ⟨t, 1⟩)).re,
    { ext := hf, sub := hR, cont := Gc, inj := Gi, up := up, pic := Ge, lo := lo, hi := hi, pm := low_mono Gc Gi up lo he cf, qm := up_anti Gc Gi up hi he cf, pc := low_cont Gc lo }⟩

/-- The rail of `a` is the upper one if `a` is not on the left. -/
theorem rails_split {N C : Set Sph} {a b : Curve} {o : Bool} {g : ℂ → Sph} (h : Rails N C (lft o a b) (rgt o a b) g) :
    (∃ s₀ s₁, Str N C a s₀ s₁ ∧ ∃ α : ℝ → ℝ, StrictAntiOn α (Icc (-4) 4) ∧ MapsTo α (Icc (-4) 4) (Ioo s₀ s₁) ∧ ∀ x ∈ Icc (-4 : ℝ) 4, g (rl (!o) x) = a.run (α x)) ∧
    ∃ s₀ s₁, Str N C b s₀ s₁ ∧ ∃ α : ℝ → ℝ, StrictAntiOn α (Icc (-4) 4) ∧ MapsTo α (Icc (-4) 4) (Ioo s₀ s₁) ∧ ∀ x ∈ Icc (-4 : ℝ) 4, g (rl o x) = b.run (α x) := by
  obtain ⟨s₀, s₁, t₀, t₁, A, B, α, β, a1, a2, a3, b1, b2, b3⟩ := h
  cases o
  · exact ⟨⟨t₀, t₁, B, β, b1, b2, b3⟩, s₀, s₁, A, α, a1, a2, a3⟩
  · exact ⟨⟨s₀, s₁, A, α, a1, a2, a3⟩, t₀, t₁, B, β, b1, b2, b3⟩

theorem on_rail {b : Bool} {p : ℂ} (h : p.im = if b then 1 else 0) : p = rl b p.re := Complex.ext rfl h

/-! ### The curves of a state -/

variable {A : Scheme} {Φ : Strand A} {N₀ : ℕ} {B₀ : ℝ} {z : Pt}

theorem thr_tr (c : Curve) (S : Set Sph) : (c.through S).trace = c.run '' Icc 0 (c.firstTime S) := by
  have hθ := N11_4Scw.cut_mem c S
  rw [show c.through S = c.part 0 (c.firstTime S) from rfl, N11_4Ssn.part_run, N11_3Fin.seg_trace (N11_3Fin.run_cont c) N11_3Fin.I0 hθ, uIcc_of_le hθ.1]

theorem P_way (z : Pt) : z.P.trace ⊆ (way z.u z.m).trace := by
  rw [Pt.P, thr_tr]; exact image_mono (Icc_subset_Icc le_rfl (N11_4Scw.cut_mem _ _).2)

theorem P_start (z : Pt) : (way z.u z.m).start ∈ z.P.trace := by
  rw [Pt.P, thr_tr]; exact ⟨0, ⟨le_rfl, (N11_4Scw.cut_mem _ _).1⟩, rfl⟩

theorem m_way (h : Ready Φ N₀ B₀ z) : z.m.trace ⊆ (way z.u z.m).trace := by
  rw [way, N7_3Fin.trace_join (N11_4Ssn.way_links h).2]; exact subset_union_right

theorem launch_P (h : Ready Φ N₀ B₀ z) : z.d.launch ∈ z.P.trace := by
  have h1 : z.d.launch ∈ (way z.u z.m).trace := by
    by_cases hi : z.μ = .idle
    · exact m_way h (h.idle hi).2.2.2.2.1
    · exact m_way h ((N11_4Sqf.P_eq h hi).2 ▸ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩)
  rw [Pt.P, thr_tr]
  exact ⟨_, ⟨(N11_4Scw.cut_mem _ _).1, le_rfl⟩, N47_2Fin.first_run h1⟩

theorem u_P (h : Ready Φ N₀ B₀ z) (hb : Boxed Φ.i Φ.a Φ.u) : z.u.1.trace ⊆ z.P.trace := by
  rw [N11_4Sqf.P_trace h fun hi => (h.idle hi).1 hb]
  exact fun p hp => Or.inl (Or.inr hp)

theorem tr_ends {c : Curve} {p : Sph} (h : p ∈ c.trace) : p = c.start ∨ p = c.finish ∨ p ∈ c.openTrace := by
  obtain ⟨t, ht, rfl⟩ := h
  rcases ht.1.eq_or_lt with k | k
  · rw [← k]; exact Or.inl rfl
  · rcases ht.2.eq_or_lt with k' | k'
    · rw [k']; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨t, ⟨k, k'⟩, rfl⟩)

abbrev cs (Φ : Strand A) : Side := N11_4Sdp.chartSide Φ.i Φ.s

theorem opp_ray (t : Side) (r : ℝ) : r ∈ t.opp.ray ↔ t.sign * r < 0 := by
  show 0 < t.opp.sign * r ↔ _
  cases t <;> simp only [Side.sign, Side.opp] <;> constructor <;> intro h <;> linarith

section lane
variable {φ : SphereMap} {V : Region} (L : N11_4Sdp.Lane Φ.a Φ.s (flk Φ z.x z.y Φ.s) z.x (cs Φ) φ V)
include L

/-- **The plane situation of a state.** -/
theorem sit (h : Ready Φ N₀ B₀ z) (hg : z.d.goal ∉ z.P.trace) (hw : (way z.u z.m).trace ⊆ closure V) (hr : z.d.region ⊆ V) :
    Sit (cs Φ) φ V (wal Φ z.y) z.x.trace z.P.trace z.d.region := by
  have eg : φ pole = z.d.goal := by rw [L.goal, h.goal, N11_4Ssn.ends_turn]
  have hop : ∀ r : ℝ, (cs Φ).sign * r < 0 → φ (realPt r) ∈ z.x.openTrace := fun r hr => by
    rw [← L.bank_mid]; exact mem_image_of_mem φ ⟨r, (opp_ray _ _).2 hr, rfl⟩
  have hcl : closure V ⊆ φ '' closure half := by
    have h1 : V = φ '' half := L.chart.1.2.2.1.image_eq.symm
    refine closure_minimal (by rw [h1]; exact image_mono subset_closure) (isClosed_closure.isCompact.image_of_continuousOn L.chart.2).isClosed
  exact
    { chart := L.chart
      inj := L.inj
      sub := L.sub
      comp := N11_4Sha.flk_wal (Φ := Φ) z.x z.y ▸ L.comp
      own := fun r hr => by
        rw [N11_4Sqq.wal_img L, N10_7Fin.rim_trace]
        refine mem_image_of_mem φ ?_
        rw [← N10_7Fin.rim_trace, N7_3Fin.alongRay_trace]; exact Or.inr ⟨r, hr, rfl⟩
      opp := fun r hr => N11_4Ssn.open_sub _ (hop r hr)
      closed := N9_8.isClosed_trace _
      conn := N12_2Fin.conn_trace _
      img := ((P_way z).trans hw).trans hcl
      miss := fun r hr hp => disjoint_left.1 h.way.off (P_way z hp) (hop r hr)
      far := by rw [eg]; exact hg
      zero := by rw [L.launch, ← h.way.start]; exact P_start z
      region := N11_4Sqq.flanks_eq (Φ := Φ) z ▸ h.region
      rsub := hr
      goal := by
        rw [eg]
        exact ((h.good.2.1.2 _ N17_2Chart.pole_mem).mono subset_closure).mem_closure N17_2Chart.pole_mem h.good.2.1.1.2.2.1.mapsTo }

/-- A point of the middle lies on the other ray. -/
theorem of_mid {p : Sph} (hp : p ∈ z.x.openTrace) : ∃ r : ℝ, (cs Φ).sign * r < 0 ∧ p = φ (realPt r) := by
  rw [← L.bank_mid] at hp
  obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hp
  exact ⟨r, (opp_ray _ _).1 hr, rfl⟩

/-- A point of the wall which is no end lies on the ray of the wall. -/
theorem of_wal {p : Sph} (hp : p ∈ wal Φ z.y) (h0 : p ≠ φ (pt 0)) (h1 : p ≠ φ pole) : ∃ r : ℝ, 0 < (cs Φ).sign * r ∧ p = φ (realPt r) := by
  rw [N11_4Sqq.wal_img L, N10_7Fin.rim_trace] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  rcases N9_3Fin.rim_cases hq with rfl | ⟨r, hr, rfl⟩
  · exact absurd rfl h1
  · refine ⟨r, lt_of_le_of_ne hr fun k => h0 ?_, rfl⟩
    have : r = 0 := by rcases side_cases (cs Φ) r with e | e <;> rw [e] at k <;> linarith
    rw [this, realPt_zero]

theorem ends_out : φ (pt 0) ∉ half ∧ φ pole ∉ half ∧ (pole = φ pole ∨ pole = φ (pt 0)) := by
  rw [L.launch, L.goal, N11_4Ssn.ends_turn]
  refine ⟨N11_4Ssn.end_out _, N11_4Ssn.end_out _, ?_⟩
  rcases N11_4Ssn.end_two Φ.b with h | h
  · rcases N11_4Ssn.end_two Φ.a with h' | h'
    · exfalso
      have e : φ (pt 0) = φ pole := by rw [L.launch, L.goal, N11_4Ssn.ends_turn, h, h']
      exact OnePoint.coe_ne_infty (0 : ℂ) (L.inj (by have := realPt_mem 0; rwa [realPt_zero] at this) pole_cl e)
    · exact Or.inr h'.symm
  · exact Or.inl h.symm

theorem x_ends {p : Sph} (hp : p ∈ z.x.trace) : p = φ (pt 0) ∨ p = φ pole ∨ p ∈ z.x.openTrace := by
  have hc := L.mid.1
  have e0 : φ (pt 0) = pt 0 ∧ φ pole = pole ∨ φ (pt 0) = pole ∧ φ pole = pt 0 := by
    rw [L.launch, L.goal]
    cases Φ.a
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨N15_7.stripChart_exchange.1.2.1, N15_7.stripChart_exchange.1.2.2⟩
  rcases tr_ends hp with rfl | rfl | k
  · rw [hc.1]; rcases e0 with ⟨e, -⟩ | ⟨-, e⟩ <;> rw [e]
    exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
  · rw [hc.2.1]; rcases e0 with ⟨-, e⟩ | ⟨e, -⟩ <;> rw [e]
    exacts [Or.inr (Or.inl rfl), Or.inl rfl]
  · exact Or.inr (Or.inr k)

end lane

/-! ### On which side the banks are seen -/

theorem dep_opp (e : End) (s : Side) : departSide e s.opp = (departSide e s).opp := by cases e <;> cases s <;> simp [departSide, Side.opp]
theorem dep_dep (e : End) (s : Side) : departSide e (departSide e s) = s := by cases e <;> cases s <;> simp [departSide, Side.opp]
theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl
theorem side_or' (s t : Side) : s = t ∨ s = t.opp := by cases s <;> cases t <;> simp [Side.opp]

theorem real_side {r : ℝ} (h : r ≠ 0) (t : Side) : 0 < t.sign * r ∨ 0 < t.opp.sign * r := by
  cases t <;> simp only [Side.sign, Side.opp] <;> rcases lt_or_gt_of_ne h with k | k <;> first | (left; linarith) | (right; linarith)

theorem bank_at (h : Ready Φ N₀ B₀ z) {r : ℝ} {s : Side} (hs : 0 < s.sign * r) :
    z.d.f (realPt r) ∈ (flk Φ z.x z.y (departSide Φ.a s)).trace ∪ z.P.trace := h.banks s ⟨_, ⟨r, hs, rfl⟩, rfl⟩

theorem sgn_x (h : Ready Φ N₀ B₀ z) {r : ℝ} (h0 : r ≠ 0) (hx : z.d.f (realPt r) ∈ z.x.openTrace) : 0 < (departSide Φ.a Φ.s.opp).sign * r := by
  rcases real_side h0 (departSide Φ.a Φ.s.opp) with k | k
  · exact k
  exfalso
  have := bank_at h k
  rw [← dep_opp, opp_opp, dep_dep, N11_4Sha.flk_wal] at this
  obtain ⟨φ, V, L, -⟩ := h.lane
  rcases this with k | k
  · rw [← N11_4Sha.flk_wal (Φ := Φ) z.x z.y] at k; exact disjoint_left.1 L.apart k hx
  · exact disjoint_left.1 h.way.off (P_way z k) hx

theorem sgn_w (h : Ready Φ N₀ B₀ z) {r : ℝ} (h0 : r ≠ 0) (hw : z.d.f (realPt r) ∈ wal Φ z.y \ z.P.trace) (hg : z.d.f (realPt r) ≠ z.d.goal) :
    0 < (departSide Φ.a Φ.s.opp).opp.sign * r := by
  rcases real_side h0 (departSide Φ.a Φ.s.opp) with k | k
  swap
  · exact k
  exfalso
  have := bank_at h k
  rw [dep_dep, ← N11_4Sqn.x_flk (Φ := Φ) z.x z.y] at this
  obtain ⟨φ, V, L, -⟩ := h.lane
  rcases this with k | k
  · rcases x_ends L k with e | e | e
    · exact hw.2 (by rw [e, L.launch, ← h.way.start]; exact P_start z)
    · exact hg (by rw [e, L.goal, h.goal, N11_4Ssn.ends_turn])
    · exact disjoint_left.1 L.apart (N11_4Sha.flk_wal (Φ := Φ) z.x z.y ▸ hw.1) e
  · exact hw.2 k

end IGBlueprint.Lib.N11_4Sqo
