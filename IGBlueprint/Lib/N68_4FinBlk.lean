import IGBlueprint.Lib.N68_4FinRev

/-!
# Node 68.4: a block which is a conformal image

`nox_block`: if the block of the curve `A` in the domain `U` is the image of a curve `B` under a conformal map of the half-plane onto `U`, continuous up to the boundary, and
`B` has no two intervals which wind around each other, then `A` has no two such intervals inside the block.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N68_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N5_3Fin (toRound ofRound)
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)

variable {A B : Curve} {a b c d : ℝ}

/-- Back to the first clock. -/
theorem nox_clk' {w y : ℝ → ℂ} {φ : ℝ → ℝ} (h : Clk φ) (e : ∀ t ∈ Icc (0 : ℝ) 1, w (φ t) = y t) (hw : ContinuousOn w (Icc 0 1)) (hn : Nox w) : Nox y := by
  intro a b c d ha hbc hd g
  have hab := g.hab
  have hcd := g.hcd
  have s1 : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha (by linarith)
  have s2 : Icc c d ⊆ Icc 0 1 := Icc_subset_Icc (by linarith) hd
  have ma := s1 (left_mem_Icc.2 hab)
  have mb := s1 (right_mem_Icc.2 hab)
  have mc := s2 (left_mem_Icc.2 hcd)
  have md := s2 (right_mem_Icc.2 hcd)
  -- times between two values
  have lift : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x ≤ y → ∀ s ∈ Icc (φ x) (φ y), ∃ t ∈ Icc x y, φ t = s := fun {x y} hx hy hxy s hs => by
    obtain ⟨t, ht, e'⟩ := intermediate_value_Icc hxy (h.cont.mono (Icc_subset_Icc hx.1 hy.2)) hs
    exact ⟨t, ht, e'⟩
  have g' : Gd w (φ a) (φ b) w (φ c) (φ d) := by
    refine ⟨h.mono ma mb hab, h.mono mc md hcd, hw.mono (Icc_subset_Icc (h.maps ma).1 (h.maps mb).2), hw.mono (Icc_subset_Icc (h.maps mc).1 (h.maps md).2),
      fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
    · obtain ⟨t, ht, rfl⟩ := lift mc md hcd s hs
      rw [e a ma, e t (s2 ht)]; exact g.p0 t ht
    · obtain ⟨t, ht, rfl⟩ := lift mc md hcd s hs
      rw [e b mb, e t (s2 ht)]; exact g.p1 t ht
    · obtain ⟨t, ht, rfl⟩ := lift ma mb hab s hs
      rw [e c mc, e t (s1 ht)]; exact g.q0 t ht
    · obtain ⟨t, ht, rfl⟩ := lift ma mb hab s hs
      rw [e d md, e t (s1 ht)]; exact g.q1 t ht
  obtain ⟨g1, b1⟩ := box_mono h.cont h.mono hab hcd s1 s2 g'
  obtain ⟨-, b2⟩ := gd_congr g1 (P' := y) (Q' := y) (fun s hs => (e s (s1 hs)).symm) fun s hs => (e s (s2 hs)).symm
  rw [b2, b1]
  exact hn _ _ _ _ (h.maps ma).1 (h.mono mb mc hbc) (h.maps md).2 g'

/-- A conformal map of the half-plane in the coordinate of the disc. -/
theorem cnf_facts {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) :
    DifferentiableOn ℂ (fun z => toRound (f (ofRound z))) (ball 0 1) ∧ InjOn (fun z => toRound (f (ofRound z))) (ball 0 1) ∧
      ContinuousOn (fun z => toRound (f (ofRound z))) (closedBall 0 1) ∧ MapsTo f (closure half) (closure half) := by
  have mc : MapsTo f (closure half) (closure half) := fun p hp =>
    closure_mono hU ((hf.1.2.2.1.mapsTo : MapsTo f half U).closure_of_continuousOn hf.2 hp)
  have mD : MapsTo ofRound (closedBall 0 1) (closure half) := fun z hz => N5_3Fin.ofRound_mem (mem_closedBall_zero_iff.1 hz)
  have mB : ∀ z ∈ ball (0 : ℂ) 1, ofRound z ∈ half := fun z hz => N5_3Fin.ofRound_mem_half hz
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, N5_3Fin.continuousOn_toRound.comp (hf.2.comp N5_3Fin.continuousOn_ofRound mD) (mc.comp mD), mc⟩
  · have hw := QuantumZipper.CA.cayleyInv_mem_H hz
    have hz1 : z ≠ 1 := fun e => by rw [e] at hz; simp at hz
    have hh : f (pt (QuantumZipper.CA.cayleyInv z)) ∈ half := hU (hf.1.2.2.1.mapsTo ⟨_, hw, rfl⟩)
    have hfin : f (pt (QuantumZipper.CA.cayleyInv z)) ≠ pole := fun e => by obtain ⟨x, -, hx⟩ := hh; rw [e] at hx; exact OnePoint.coe_ne_infty x hx
    have k1 := hf.1.2.2.2.2 _ (mem_image_of_mem pt hw) hfin
    have k2 : DifferentiableAt ℂ (localCoord f ∘ QuantumZipper.CA.cayleyInv) z := k1.comp z (QuantumZipper.CA.differentiableAt_cayleyInv hz1)
    have hv : ((localCoord f ∘ QuantumZipper.CA.cayleyInv) z) ∈ H := by
      obtain ⟨x, hx, e⟩ := hh
      show value (f (pt (QuantumZipper.CA.cayleyInv z))) ∈ H
      rw [← e]; exact hx
    have hne : (localCoord f ∘ QuantumZipper.CA.cayleyInv) z + Complex.I ≠ 0 := fun e => by
      have h1 := congrArg Complex.im e
      have h2 : 0 < ((localCoord f ∘ QuantumZipper.CA.cayleyInv) z).im := hv
      simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at h1
      linarith
    have k3 : DifferentiableAt ℂ (fun x => ((localCoord f ∘ QuantumZipper.CA.cayleyInv) x - Complex.I) / ((localCoord f ∘ QuantumZipper.CA.cayleyInv) x + Complex.I)) z :=
      (k2.sub_const _).div (k2.add_const _) hne
    refine (k3.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    have hx' : f (pt (QuantumZipper.CA.cayleyInv x)) ∈ half := hU (hf.1.2.2.1.mapsTo ⟨_, QuantumZipper.CA.cayleyInv_mem_H hx, rfl⟩)
    show toRound (f (ofRound x)) = _
    rw [N5_3Fin.ofRound_ball hx]
    obtain ⟨v, hv, e⟩ := hx'
    show toRound (f (pt (QuantumZipper.CA.cayleyInv x))) = (value (f (pt (QuantumZipper.CA.cayleyInv x))) - Complex.I) / (value (f (pt (QuantumZipper.CA.cayleyInv x))) + Complex.I)
    rw [← e]; rfl
  · have h1 := N5_3Fin.injOn_toRound (mc (subset_closure (mB z hz))) (mc (subset_closure (mB w hw))) e
    have h2 := congrArg toRound (hf.1.2.2.1.injOn (mB z hz) (mB w hw) h1)
    rwa [N5_3Fin.toRound_ofRound, N5_3Fin.toRound_ofRound] at h2

/-- **The image of a curve without winding.** -/
theorem nox_image {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) (hB : B.trace ⊆ closure half) (hn : Nox (crv B)) :
    Nox fun t => toRound (f (B.run t)) := by
  obtain ⟨h1, h2, h3, h4⟩ := cnf_facts hf hU
  intro a b c d ha hbc hd g
  have hbd := hbc.trans g.hcd
  have e : ∀ t ∈ unitInterval, toRound (f (ofRound (crv B t))) = toRound (f (B.run t)) := fun t ht => by
    show toRound (f (ofRound (toRound (B.run t)))) = _
    rw [N5_3Fin.ofRound_toRound (run_cl hB ht)]
  have s1 : Icc a b ⊆ unitInterval := Icc_subset_Icc ha (hbd.trans hd)
  have s2 : Icc c d ⊆ unitInterval := Icc_subset_Icc (ha.trans (g.hab.trans hbc)) hd
  obtain ⟨g1, b1⟩ := gd_congr g (P' := (fun z => toRound (f (ofRound z))) ∘ crv B) (Q' := (fun z => toRound (f (ofRound z))) ∘ crv B)
    (fun s hs => e s (s1 hs)) fun s hs => e s (s2 hs)
  have cc := crv_cont hB
  obtain ⟨g2, b2⟩ := box_conf h1 h2 h3 (cc.mono s1) (cc.mono s2) (fun s hs => mem_closedBall_zero_iff.2 (crv_disc hB (s1 hs)))
    (fun s hs => mem_closedBall_zero_iff.2 (crv_disc hB (s2 hs))) g1
  rw [← b1, b2]
  exact hn a b c d ha hbc hd g2

/-- **A block which is the image of a curve without winding.** -/
theorem nox_block {f : SphereMap} {U : Region} (hf : Extended f half U) (hU : U ⊆ half) (hA : A.trace ⊆ closure half) (hB : B.trace ⊆ closure half)
    (h : A.inBlock U = B.map f) (hs : 0 ≤ A.firstIn U) (hl : A.lastIn U ≤ 1) (hn : Nox (crv B)) (ha : A.firstIn U ≤ a) (hbc : b ≤ c) (hd : d ≤ A.lastIn U)
    (g : Gd (crv A) a b (crv A) c d) : box (crv A) a b (crv A) c d = 0 := by
  have hab := g.hab
  have hcd := g.hcd
  set s := A.firstIn U with hsd
  set l := A.lastIn U with hld
  have hsl : s < l := by
    refine lt_of_le_of_ne (by linarith) fun e => ?_
    have h1 : a = c := by linarith
    exact g.p0 c (left_mem_Icc.2 hcd) (by rw [h1])
  have hp : 0 < l - s := by linarith
  -- the two representatives
  have cB : ContinuousOn (fun t => f (B.run t)) (Icc 0 1) := hf.2.comp (N59_2Fin.continuous_run B).continuousOn fun _ ht => run_cl hB ht
  have cA : ContinuousOn (fun t => A.run (s + (l - s) * t)) (Icc 0 1) := ((N59_2Fin.continuous_run A).comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := exists_clocked cB
  obtain ⟨ψ, hψ⟩ := exists_clocked cA
  have n1 : Nox (crv (B.map f)) := nox_clk hφ.toClk (fun t ht => congrArg toRound (hφ.run t ht)) (nox_image hf hU hB hn)
  have hAp : (A.inBlock U).trace ⊆ closure half := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hψ.surj ht
    have e := hψ.run u hu
    rw [show A.inBlock U = Curve.ofFun fun t => A.run (s + (l - s) * t) from rfl, e]
    exact run_cl hA ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  rw [← h] at n1
  have n2 : Nox fun t => toRound (A.run (s + (l - s) * t)) := nox_clk' hψ.toClk (fun t ht => congrArg toRound (hψ.run t ht)) (crv_cont hAp) n1
  -- the affine clock
  have val : ∀ x : ℝ, s + (l - s) * ((x - s) / (l - s)) = x := fun x => by field_simp; ring
  have hm : MonotoneOn (fun x : ℝ => (x - s) / (l - s)) univ := fun x _ y _ hxy => div_le_div_of_nonneg_right (by linarith) hp.le
  have hc : ContinuousOn (fun x : ℝ => (x - s) / (l - s)) univ := (by fun_prop : Continuous fun x : ℝ => (x - s) / (l - s)).continuousOn
  have m01 : ∀ {x : ℝ}, s ≤ x → x ≤ l → (x - s) / (l - s) ∈ Icc (0 : ℝ) 1 := fun h1 h2 => ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).2 (by linarith)⟩
  have back : ∀ {x y u : ℝ}, u ∈ Icc ((x - s) / (l - s)) ((y - s) / (l - s)) → s + (l - s) * u ∈ Icc x y := fun {x y u} hu => by
    have h1 := (div_le_iff₀ hp).1 hu.1
    have h2 := (le_div_iff₀ hp).1 hu.2
    exact ⟨by linarith, by linarith⟩
  have cc := crv_cont hA
  have ccx : ∀ {x y : ℝ}, s ≤ x → y ≤ l → ContinuousOn (fun t => toRound (A.run (s + (l - s) * t))) (Icc ((x - s) / (l - s)) ((y - s) / (l - s))) := fun {x y} hx hy =>
    (cc.mono (Icc_subset_Icc (hs.trans hx) (hy.trans hl))).comp (by fun_prop) fun u hu => back hu
  have g' : Gd (fun t => toRound (A.run (s + (l - s) * t))) ((a - s) / (l - s)) ((b - s) / (l - s)) (fun t => toRound (A.run (s + (l - s) * t))) ((c - s) / (l - s)) ((d - s) / (l - s)) := by
    refine ⟨hm trivial trivial hab, hm trivial trivial hcd, ccx ha (by linarith), ccx (by linarith) hd, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · simp only [val]; exact g.p0 _ (back hu)
    · simp only [val]; exact g.p1 _ (back hu)
    · simp only [val]; exact g.q0 _ (back hu)
    · simp only [val]; exact g.q1 _ (back hu)
  have k := (box_mono hc hm hab hcd (subset_univ _) (subset_univ _) g').2
  simp only [val] at k
  exact k.trans (n2 _ _ _ _ (m01 ha (by linarith)).1 (hm trivial trivial hbc) (m01 (by linarith) hd).2 g')

end IGBlueprint.Lib.N68_4Fin
