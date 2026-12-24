import IGBlueprint.Lib.N46_3FinGdXThr
import IGBlueprint.Lib.N46_3FinAsm

/-!
# Node 46.3, `GoodStep`: a visit read from 46.1

`Seen`: at the visit to the label `z i` the lift is `u`, the two arms from `u` are in the past, and the domain of zero is the inside of their loop.
`seen_of`: this follows from `stripAtVisit`; in particular a label which is inside is visited.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N46_3Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_5Fin

attribute [-instance] curveTopology

variable {K : ℝ} {p : Seed} {z : ℕ → ℂ} {g : WPField p.r} {i : ℕ} {u : ℂ}

/-- The past at the visit to `z i`. -/
def pas (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i : ℕ) (g : WPField p.r) : Set ℂ := (strp K p g).X '' Iic ((strp K p g).phys (tm K p z i g))

/-- The visit to `z i` seen from the arms. -/
structure Seen (K : ℝ) (p : Seed) (z : ℕ → ℂ) (i : ℕ) (g : WPField p.r) (u : ℂ) : Prop where
  act : g ∈ act K p z i
  lift : (strp K p g).liftAt (tm K p z i g) = u
  one : Ari (regularArms p g.rep u).1 u
  two : Ari (regularArms p g.rep u).2 u
  loop : loopAtZero (regularArms p g.rep u).1.physical (regularArms p g.rep u).2.physical (pt '' points (dom K p z i g))
  sub1 : range (regularArms p g.rep u).1.pos ⊆ pas K p z i g
  sub2 : range (regularArms p g.rep u).2.pos ⊆ pas K p z i g
  site : N46_2Fin.Site (dom K p z i g)

theorem arm_sub {a : OffRay} (h : Ari a u) {A : Region} {P : Set ℂ} (h1 : a.packedArc.trace ⊆ A) (h2 : expPacked '' A ⊆ insert pole (pt '' P)) :
    range a.pos ⊆ P := by
  have h5 : a.packedArc = Curve.ofFun fun t => pt (fn a t) := by
    unfold OffRay.packedArc
    congr 1; funext t
    unfold fn; split_ifs <;> rfl
  have h6 : a.packedArc.trace = (fun t => pt (fn a t)) '' Icc 0 1 := by
    rw [h5]; exact N5_2.trace_ofFun (OnePoint.continuous_coe.comp_continuousOn (fn_cont h))
  have key : ∀ s, 0 ≤ s → a.pos s ∈ P := fun s hs => by
    obtain ⟨h0, h1'⟩ := lb_mem hs
    have h7 : pt (fn a (lb s)) ∈ A := h1 (h6 ▸ ⟨lb s, ⟨h0, h1'.le⟩, rfl⟩)
    have h8 := h2 ⟨_, h7, rfl⟩
    rw [exp_fn, gn_lt h1', lk_lb hs] at h8
    rcases h8 with h8 | ⟨w, hw, e⟩
    · exact absurd h8 (OnePoint.coe_ne_infty _)
    · rwa [← OnePoint.coe_injective e]
  rintro _ ⟨s, rfl⟩
  rcases le_total 0 s with hs | hs
  · exact key s hs
  · have h7 : a.pos s = a.pos 0 := congrArg Complex.exp ((h.base s hs).trans (h.base 0 le_rfl).symm)
    rw [h7]; exact key 0 le_rfl

/-- The past has an inside. -/
theorem past_open {c : Curve} (E : Ends c) {t : ℝ} {G : Region} (hG : JordanDisk G) (h : G ⊆ c.run '' Icc 0 (kc t)) :
    ∃ O : Set ℂ, IsOpen O ∧ O.Nonempty ∧ O ⊆ (lin c).X '' Iic t := by
  obtain ⟨f, ⟨⟨-, ⟨hO, ⟨x, hx⟩, -⟩, -⟩, -⟩, -⟩ := hG
  have h1 : ∀ y ∈ G, y = pt 1 ∨ ∃ r ≤ t, y = packed ((lin c).L r) := fun y hy => by
    obtain ⟨s, hs, rfl⟩ := h hy
    rcases hs.1.eq_or_lt with rfl | hs0
    · exact .inl E.start
    · obtain ⟨r, rfl⟩ := kc_surj ⟨hs0, hs.2.trans_lt (kc_mem t).2⟩
      exact .inr ⟨r, kc_mono.le_iff_le.1 hs.2, run_kc E r⟩
  have h2 : ∃ w, packed w ∈ G := by
    by_contra hn
    push Not at hn
    have h3 : ∀ y ∈ G, y = pt 1 := fun y hy => (h1 y hy).resolve_right fun ⟨r, _, e⟩ => hn _ (e ▸ hy)
    have h4 : pt ⁻¹' G = {(1 : ℂ)} := by
      ext w
      constructor
      · exact fun hw => OnePoint.coe_injective (h3 _ hw)
      · rintro rfl; show pt 1 ∈ G; rw [← h3 x hx]; exact hx
    exact not_isOpen_singleton (1 : ℂ) (h4 ▸ hO.preimage OnePoint.continuous_coe)
  obtain ⟨w, hw⟩ := h2
  refine ⟨Complex.exp '' {w | packed w ∈ G}, Complex.isOpenMap_exp _ (hO.preimage (OnePoint.continuous_coe.comp continuous_pk)), ⟨_, w, hw, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rcases h1 _ hv with e | ⟨r, hr, e⟩
  · exfalso
    have h4 : pk v = 1 := OnePoint.coe_injective e
    have h5 : |(pk v).re| + |(pk v).im| < 1 := pk_mem v
    rw [h4] at h5; norm_num at h5
  · exact ⟨r, hr, by rw [packed_injective e]; rfl⟩

/-- **A visit.** -/
theorem seen_of (h : Geo K p z g) (hu : Complex.exp u = z i) (hv : stripAtVisit K p u g.rep)
    (c1 : Continuous (regularArms p g.rep u).1.u) (c2 : Continuous (regularArms p g.rep u).2.u)
    (b1 : ∀ t ≤ 0, (regularArms p g.rep u).1.u t = u) (b2 : ∀ t ≤ 0, (regularArms p g.rep u).2.u t = u) : Seen K p z i g u := by
  obtain ⟨-, h2, i1, i2, -, -, ⟨G, hG, hB, hF⟩, hL⟩ := hv
  have a1 : Ari (regularArms p g.rep u).1 u := ⟨c1, b1, i1⟩
  have a2 : Ari (regularArms p g.rep u).2 u := ⟨c2, b2, i2⟩
  set c := highStrip K p g.rep with hc
  have E : Ends c := h.ends
  have hd : (lin c).valid := h.valid
  have hk : (lin c).clock := h.clk
  have hin : packed u ∈ c.trace := by
    by_contra hn
    exact connectedComponentIn_subset _ _ hL.2.1 (zero_not E hn)
  obtain ⟨t, e1, e2, e3⟩ := thr_c E hin
  have e3' : expPacked '' (stripPrefix K p u g.rep).trace = Pst (lin c) t := e3
  rw [e3'] at h2 hL
  have hX : (lin c).X t = z i := by rw [← hu, ← e1]; rfl
  have hact : g ∈ act K p z i := h.least (s := (lin c).time t) (by
    show (lin c).X ((lin c).phys ((lin c).time t)) = z i
    rw [phys_time hk, hX])
  have hf : (lin c).X ((lin c).phys (tm K p z i g)) = z i := hit hact
  have hfirst : ∀ s < (lin c).phys (tm K p z i g), (lin c).X s ≠ z i := fun s hs he => by
    obtain ⟨r, rfl⟩ := phys_surj hk s
    exact absurd (tm_le hact (s := r) he) (not_le.2 ((phys_mono hk).lt_iff_lt.1 hs))
  have e4 := thr_x E hf hfirst
  rw [hu] at h2
  have e5 : (lin c).phys (tm K p z i g) = t := pst_inj hd (e4.symm.trans h2)
  have e6 : pt '' points (dom K p z i g) = zeroComponent (Pst (lin c) t) := by
    rw [zero_comp, ← e5]
    exact congrArg _ (N45_1Fin.points_region hd _)
  have e7 : Pst (lin c) t = insert pole (pt '' pas K p z i g) := by rw [← e5]; rfl
  have hB' : (stripPrefix K p u g.rep).trace = closure G := hB
  have hFB : ∀ x, x ∈ frontier G → x ∈ (stripPrefix K p u g.rep).trace := fun x hx => hB' ▸ frontier_subset_closure hx
  have hsub : expPacked '' (stripPrefix K p u g.rep).trace ⊆ insert pole (pt '' pas K p z i g) := by rw [e3', e7]
  refine ⟨hact, by rw [← e1, ← e5]; rfl, a1, a2, by rw [e6]; exact hL, arm_sub a1 (fun x hx => hFB x (hF ▸ .inl hx)) hsub,
    arm_sub a2 (fun x hx => hFB x (hF ▸ .inr hx)) hsub, ?_⟩
  obtain ⟨O, o1, ⟨x, hx⟩, o3⟩ := past_open E hG (t := t) (fun x hx => e2 ▸ hB' ▸ subset_closure hx)
  refine ⟨x, ?_⟩
  rw [N46_2Fin.points_out]
  intro hx'
  obtain ⟨y, hy, hyU⟩ := mem_closure_iff.1 hx' O o1 hx
  have h8 : pt y ∈ zeroComponent (Pst (lin c) t) := e6 ▸ ⟨y, hyU, rfl⟩
  exact connectedComponentIn_subset _ _ h8 (.inr ⟨y, o3 hy, rfl⟩)

/-- **The loop determines its inside.** -/
theorem loop_inj {a b : Curve} {U V : Region} (h : loopAtZero a b U) (h' : loopAtZero a b V) : U = V := by
  obtain ⟨hU, zU, q, hq, -, -, fU, -⟩ := h
  obtain ⟨hV, zV, q', hq', -, -, fV, -⟩ := h'
  obtain rfl := hq.unique hq'
  have hF : frontier U = frontier V := fU.trans fV.symm
  have key : ∀ {A B : Region}, IsOpen A → IsPreconnected A → pt 0 ∈ A → pt 0 ∈ B → IsOpen B → frontier A = frontier B → A ⊆ B := fun {A B} oA cA zA zB oB e => by
    refine cA.subset_left_of_subset_union oB isClosed_closure.isOpen_compl
      ((disjoint_compl_right (a := B)).mono_right (compl_subset_compl.2 subset_closure)) (fun x hx => ?_) ⟨_, zA, zB⟩
    by_cases hB : x ∈ closure B
    · left
      by_contra hn
      have h1 : x ∈ frontier A := e ▸ ⟨hB, by rw [oB.interior_eq]; exact hn⟩
      rw [oA.frontier_eq] at h1
      exact h1.2 hx
    · exact .inr hB
  have hj : ∀ {A : Region}, JordanDisk A → IsOpen A ∧ IsPreconnected A := fun {A} hA => by
    obtain ⟨f, ⟨⟨-, ⟨h1, -, h2⟩, -⟩, -⟩, -⟩ := hA
    exact ⟨h1, h2⟩
  exact (key (hj hU).1 (hj hU).2 zU zV (hj hV).1 hF).antisymm (key (hj hV).1 (hj hV).2 zV zU (hj hU).1 hF.symm)

end IGBlueprint.Lib.N46_3Fin
