import IGBlueprint.Lib.N77_5FinPrdClnMod
import IGBlueprint.Lib.N77_5FinPrdClnNul
import IGBlueprint.Lib.N29_10FinRun

/-!
# 77.5, the product clause: clean ribbons (`CleanStep`)

The ends `c`, `e` of the second ribbon are given by the stubs (`ends_unique`), so for almost every retained data they are two fixed points, and
the second path almost surely meets both neighbouring lifts of the first path over them or none (`null_event`). A confined second path is
at `c` and at `e`, so it has there contacts of the first path with its translate, and between them it is in the second ribbon or on the stubs,
off the first ribbon. The geometry (`mid_clean`, `path_clean`) gives the claim.
-/

set_option autoImplicit false
noncomputable section

attribute [-instance] IGBlueprint.curveTopology

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N77_5FinPrd

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_5Fin (lineArc)
open IGBlueprint.Lib.N77_5FinFst.Len

local notation "𝕀" => unitInterval
local notation "ℓt" => N29_5Fin.lt

namespace Cln

open IGBlueprint.Lib.N77_5FinPrd.Fgo

theorem part_mem (c : Curve) {p q t : ℝ} (ht : t ∈ uIcc p q) : c.run t ∈ (c.part p q).trace := by
  have hF : Continuous fun s : ℝ => c.run (p + (q - p) * s) := (N17_2Window.continuous_run c).comp (by fun_prop)
  show _ ∈ (Curve.ofFun fun s => c.run (p + (q - p) * s)).trace
  rw [N30_2Trace.trace_ofFun hF.continuousOn]
  rw [← segment_eq_uIcc, segment_eq_image'] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact ⟨s, hs, by simp only [smul_eq_mul]; ring_nf⟩

/-- A part of a curve from a point which is visited once: at inner times it reads the curve at inner times. -/
theorem part_open {X : Curve} {l f : ℝ} (hl : l ∈ 𝕀) (hf : f ∈ 𝕀) (hlf : l < f) {P Q : Sph} (h0 : X.run l = P) (h1 : X.run f = Q)
    (hP : ∀ r ∈ 𝕀, X.run r = P → r = l) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃ r ∈ Ioo l f, (X.part l f).run u = X.run r := by
  have hF : Continuous fun s : ℝ => X.run (l + (f - l) * s) := (N17_2Window.continuous_run X).comp (by fun_prop)
  let g : RawCurve := ⟨fun s => X.run (l + (f - l) * s), hF.comp continuous_subtype_val⟩
  have hg : X.part l f = Curve.ofRaw g := N1_2.ofFun_eq_ofRaw (q := g) fun _ => rfl
  obtain ⟨r, -, mr, gr, -⟩ := chase (g := (X.part l f).rep) (g' := g) (by rw [N17_2Chart.ofRaw_rep, hg])
  have gr' : ∀ {v : ℝ} (hv : v ∈ 𝕀), (X.part l f).run v = X.run (l + (f - l) * (r ⟨v, hv⟩ : ℝ)) := fun {v} hv => by
    rw [show (X.part l f).run v = (X.part l f).run ((⟨v, hv⟩ : 𝕀) : ℝ) from rfl, N17_2Chart.run_coe, gr]; rfl
  have mI : ∀ s : 𝕀, l + (f - l) * (s : ℝ) ∈ 𝕀 := fun s =>
    ⟨by nlinarith [hl.1, s.2.1], by nlinarith [hf.2, s.2.2]⟩
  have hPQ : P ≠ Q := fun h => hlf.ne' (hP f hf (h1.trans h.symm))
  have e0 : (X.part l f).start = P := by rw [N1_1J.part_start, h0]
  have e1 : (X.part l f).finish = Q := by rw [N1_1J.part_finish, h1]
  have nc := N29_10Fin.curve_nc (A := X.part l f) (by rw [e0, e1]; exact hPQ)
  have huI := Ioo_subset_Icc_self hu
  have pos : 0 < f - l := sub_pos.2 hlf
  refine ⟨_, ⟨?_, ?_⟩, gr' huI⟩
  · rcases (r ⟨u, huI⟩).2.1.eq_or_lt with h | h
    · exfalso
      obtain ⟨t, ht, hne⟩ := nc 0 ⟨le_rfl, zero_le_one⟩ u huI hu.1
      have htI : t ∈ 𝕀 := ⟨ht.1, ht.2.trans huI.2⟩
      refine hne ?_
      have h2 : (r ⟨t, htI⟩ : ℝ) = 0 := le_antisymm (h ▸ mr (show (⟨t, htI⟩ : 𝕀) ≤ ⟨u, huI⟩ from ht.2)) (r _).2.1
      rw [gr' htI, h2, mul_zero, add_zero, h0]; exact e0.symm
    · nlinarith
  · rcases (r ⟨u, huI⟩).2.2.eq_or_lt with h | h
    · exfalso
      obtain ⟨t, ht, hne⟩ := nc u huI 1 ⟨zero_le_one, le_rfl⟩ hu.2
      have htI : t ∈ 𝕀 := ⟨huI.1.trans ht.1, ht.2⟩
      refine hne ?_
      have h2 : (r ⟨t, htI⟩ : ℝ) = 1 := le_antisymm (r _).2.2 (h ▸ mr (show (⟨u, huI⟩ : 𝕀) ≤ ⟨t, htI⟩ from ht.1))
      rw [gr' htI, gr' huI, h2, h]
    · nlinarith

variable {A D : Curve} {j : ℤ} {x : DirectedPair} {B C : Ribbon} {a b : Passage}

/-- The two lifts meet over the point, or the second path is not there. -/
def Good (c : Sph) (a b : Passage) : Prop := ∀ z : ℂ, z ≠ 0 → c = pt z → ¬ Bad z a b

/-- **Over a good point of the first path the second path has a contact.** -/
theorem contact_of (ho : orderedLifts a b x) {c : Sph} (hc : c ∈ x.1.trace) (hg : Good c a b) {σ : ℝ} (hσ : σ ∈ 𝕀) (e : ex b σ = c) :
    ∃ s₀ s₁, Ct a b s₀ s₁ σ := by
  have i0 : (0 : ℝ) ∈ 𝕀 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ 𝕀 := ⟨zero_le_one, le_rfl⟩
  rcases N29_5Fin.Icc_cases hσ with rfl | rfl | h
  · exact ⟨0, 0, i0, i0, i0, by simp only [N29_5Fin.lineArc_zero], by simp only [N29_5Fin.lineArc_zero]⟩
  · exact ⟨1, 1, i1, i1, i1, by simp only [N29_5Fin.lineArc_one], by simp only [N29_5Fin.lineArc_one]⟩
  rw [ex_mid h] at e
  have pa := N77_5Tips.properLine_of_line ho.1.1
  obtain ⟨s, hs⟩ := N77_5Tips.mem_trace_lift pa ho.1.2 (Complex.exp_ne_zero _) (e ▸ hc)
  obtain ⟨n, hn⟩ := deck_of_exp hs.symm
  have h1 := near_level pa (N77_5Tips.ordered_of ho) (n := n) ⟨s, hn.symm⟩ ⟨_, rfl⟩
  have h2 : ¬ One a (b.pos (ℓt σ)) := fun h2 => hg _ (Complex.exp_ne_zero _) e.symm ⟨_, rfl, ⟨_, rfl⟩, h2⟩
  have h3 : b.pos (ℓt σ) ∈ range a.pos ∧ b.pos (ℓt σ) ∈ range (a.translate 1).pos := by
    unfold One at h2
    rcases h1 with h1 | h1
    · exact ⟨h1, by_contra fun h4 => h2 (.inl ⟨h1, h4⟩)⟩
    · exact ⟨by_contra fun h4 => h2 (.inr ⟨h1, h4⟩), h1⟩
  obtain ⟨u₀, hu₀, e₀⟩ := arcs_of h h3 (.inl rfl)
  obtain ⟨u₁, hu₁, e₁⟩ := arcs_of h h3 (.inr rfl)
  rw [N77_5Tips.translate_zero] at e₀
  exact ⟨u₀, u₁, Ioo_subset_Icc_self hu₀, Ioo_subset_Icc_self hu₁, hσ, e₀.symm, e₁.symm⟩

/-- **The geometry of confined paths**, if the two ends of the second ribbon are good points. -/
theorem clean_of (hd : Disjoint (innerFill A) (outerFill D)) (hk : keepsStubs A D j x) (hr : ribbonPair B C A D j)
    (hBc : B.confined (mid A D x.1)) (hCc : C.confined (x.2.outerPart C.entry C.exit))
    (gc : Good C.entry (heldLift x.1) (relativeLift (heldLift x.1) x.2)) (ge : Good C.exit (heldLift x.1) (relativeLift (heldLift x.1) x.2)) :
    (mid A D x.1).openTrace ⊆ B.outer ∧ Disjoint x.2.trace B.outer := by
  obtain ⟨en, ee, -⟩ := mdl_of hd hr
  obtain ⟨-, α, β, -, -, -, -, S, -⟩ := stubs_shift hd hk hk
  have ho := hk.2.2.2.2.2.2.2
  set a := heldLift x.1 with ha
  set b := relativeLift a x.2 with hb
  obtain ⟨hB, hC, hBf, hCf, hBC, hR, -⟩ := hr
  have hAD : Disjoint A.trace D.trace := hd.mono (trace_fill A) (trace_fill' D)
  have H : Sc A D a b x α β B := ⟨ho, S, hB, hBf.2.2, hBf.2.1.2.1, hR.mono_left subset_union_left, hAD, outer_mid ho.1 S hBc.2.2⟩
  have tA : A.trace ⊆ x.1.trace := by rw [trace_ex ho.1, ← S.trA]; exact image_mono (Icc_subset_Icc_right S.mT.2.le)
  have tD : D.trace ⊆ x.1.trace := by rw [trace_ex ho.1, ← S.trD]; exact image_mono (Icc_subset_Icc_left S.mU.1.le)
  -- the piece of the second path
  obtain ⟨φ, ψ, hc⟩ := exists_clk ho.2.1
  set l := x.2.lastTime C.entry with hl
  set f := x.2.firstTime {C.exit} with hf
  have lI : l ∈ 𝕀 := last_mem _ _
  have fI : f ∈ 𝕀 := first_mem _ _
  have r0 : x.2.run l = C.entry := by rw [← hCc.1]; exact (N1_1J.part_start _ _ _).symm
  have r1 : x.2.run f = C.exit := by rw [← hCc.2.1]; exact (N1_1J.part_finish _ _ _).symm
  have e0 : ex b (ψ l) = C.entry := by rw [← hc.run _ (hc.mψ lI), hc.φψ l lI, r0]
  have e1 : ex b (ψ f) = C.exit := by rw [← hc.run _ (hc.mψ fI), hc.φψ f fI, r1]
  obtain ⟨c₀, c₁, cc⟩ := contact_of ho (tA en) gc (hc.mψ lI) e0
  obtain ⟨d₀, d₁, ce⟩ := contact_of ho (tD ee) ge (hc.mψ fI) e1
  have offA : ∀ {p : Sph}, p ∈ A.trace ∪ D.trace → p ∉ B.outer := fun {p} hp hp' => disjoint_left.1 H.hd hp' hp
  have T : Two A D a b B c₀ c₁ (ψ l) d₀ d₁ (ψ f) := by
    refine ⟨cc, ce, by rw [e0]; exact en, by rw [e1]; exact ee, fun t ht => ?_⟩
    have htI : t ∈ 𝕀 := uIcc_subset_Icc (hc.mψ lI) (hc.mψ fI) ht
    have h1 : φ t ∈ uIcc l f := by
      have := (hc.mono.monotoneOn.mono (uIcc_subset_Icc (hc.mψ lI) (hc.mψ fI))).mapsTo_uIcc ht
      rwa [hc.φψ l lI, hc.φψ f fI] at this
    rw [← hc.run t htI]
    obtain ⟨u, hu, e⟩ := part_mem x.2 h1
    rw [← e]
    rcases hu.1.eq_or_lt with h | h
    · rw [← h]; exact offA (.inl (by show (x.2.outerPart C.entry C.exit).start ∈ _; rw [hCc.1]; exact en))
    rcases hu.2.eq_or_lt with h' | h'
    · rw [h']; exact offA (.inr (by show (x.2.outerPart C.entry C.exit).finish ∈ _; rw [hCc.2.1]; exact ee))
    · rcases hCc.2.2 ⟨u, ⟨h, h'⟩, rfl⟩ with h2 | h2
      · exact fun h3 => disjoint_left.1 hBC h3 (hC.2.1 h2)
      · exact offA (hCf.2.1.2.1 h2)
  constructor
  · -- the middle of the first path
    obtain ⟨φ', ψ', hc'⟩ := exists_clk ho.1
    have hT := Ioo_subset_Icc_self S.mT
    have hU := Ioo_subset_Icc_self S.mU
    have v0 : ∀ r ∈ 𝕀, x.1.run r = A.finish → r = φ' α := fun r hr e => by
      rw [← S.uT (ψ' r) (hc'.mψ hr) (by rw [← hc'.run _ (hc'.mψ hr), hc'.φψ r hr, e]), hc'.φψ r hr]
    have v1 : ∀ r ∈ 𝕀, x.1.run r = D.start → r = φ' β := fun r hr e => by
      rw [← S.uU (ψ' r) (hc'.mψ hr) (by rw [← hc'.run _ (hc'.mψ hr), hc'.φψ r hr, e]), hc'.φψ r hr]
    have w0 : x.1.run (φ' α) = A.finish := by rw [hc'.run _ hT, S.tT]
    have w1 : x.1.run (φ' β) = D.start := by rw [hc'.run _ hU, S.tU]
    have f0 : x.1.firstTime {A.finish} = φ' α :=
      v0 _ (first_mem _ _) (N17_2Step.firstTime_spec (c := x.1) (z := A.finish) ⟨_, hc'.mφ hT, w0⟩).2
    have f1 : x.1.firstTime {D.start} = φ' β :=
      v1 _ (first_mem _ _) (N17_2Step.firstTime_spec (c := x.1) (z := D.start) ⟨_, hc'.mφ hU, w1⟩).2
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨r, hr, e⟩ := part_open (hc'.mφ hT) (hc'.mφ hU) (hc'.mono hT hU S.TU) w0 w1 v0 hu
    have e' : (mid A D x.1).run u = x.1.run r := by
      show (x.1.part (x.1.firstTime {A.finish}) (x.1.firstTime {D.start})).run u = _
      rw [f0, f1]; exact e
    have hrI : r ∈ 𝕀 := ⟨(hc'.mφ hT).1.trans hr.1.le, hr.2.le.trans (hc'.mφ hU).2⟩
    have h1 : ψ' r ∈ Ioo α β := by
      constructor
      · by_contra hn
        have := hc'.mono.monotoneOn (hc'.mψ hrI) hT (not_lt.1 hn)
        rw [hc'.φψ r hrI] at this
        exact absurd hr.1 (not_lt.2 this)
      · by_contra hn
        have := hc'.mono.monotoneOn hU (hc'.mψ hrI) (not_lt.1 hn)
        rw [hc'.φψ r hrI] at this
        exact absurd hr.2 (not_lt.2 this)
    rw [e', ← hc'.φψ r hrI, hc'.run _ (hc'.mψ hrI)]
    exact mid_clean H T h1
  · rw [trace_ex ho.2.1, disjoint_left]
    rintro _ ⟨t, ht, rfl⟩
    exact path_clean H T ht

end Cln

open Cln in
/-- **3. Clean.** -/
theorem cleanStep : CleanStep := by
  intro p hp P hP s t hm hn K hKm hK hkeep
  have hnull := null_event p hp P hP (fun X => retainedPair X s t) {X | singleEnds X s t} hm hn K hK
  filter_upwards [hkeep, hnull] with w hw hw' hd
  by_cases hex : ∃ B C, ribbonPair B C w.1 (invertedReverse w.2.1) w.2.2
  swap
  · exact Eventually.of_forall fun x B C hr => absurd ⟨B, C, hr⟩ hex
  obtain ⟨B₀, C₀, h₀⟩ := hex
  -- for a fixed point the event has probability one
  have good : ∀ c : Sph, ∀ᵐ x ∂K w, orderedLifts (heldLift x.1) (relativeLift (heldLift x.1) x.2) x →
      Good c (heldLift x.1) (relativeLift (heldLift x.1) x.2) := by
    intro c
    induction c using OnePoint.rec with
    | infty => exact Eventually.of_forall fun x _ z _ h => absurd h (OnePoint.infty_ne_coe _)
    | coe z =>
      by_cases hz : z = 0
      · exact Eventually.of_forall fun x _ z' hz' h => absurd ((OnePoint.coe_injective h).symm.trans hz) hz'
      · filter_upwards [hw' z hz] with x hx ho z' _ h
        obtain rfl : z = z' := OnePoint.coe_injective h
        exact hx ho
  filter_upwards [hw, good C₀.entry, good C₀.exit] with x hx g0 g1 B C hr hBc hCc
  obtain ⟨u0, u1⟩ := ends_unique hd h₀ hr
  have ho := hx.2.2.2.2.2.2.2
  exact clean_of hd hx hr hBc hCc (u0 ▸ g0 ho) (u1 ▸ g1 ho)

end IGBlueprint.Lib.N77_5FinPrd
