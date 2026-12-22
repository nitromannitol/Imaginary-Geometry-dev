import IGBlueprint.Lib.N34_4BandAssembly
import IGBlueprint.Lib.N34_4BandDense

/-!
# Node 34.4, `bandOrder`: the lift of the block from a lift of the half contour into the band

`lift_of_band` turns a continuous lift `F` of the half contour into the closure of the band,
together with the description `RoomEnds` of the two ends of the room, into the lifted block used
by `ordered_of_pieces`.  `run_lift` produces `F` from a lift in the logarithmic contour time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3

/-- The part of the band outside the room `D` splits into a lower and an upper part with disjoint
closures, which meet the closure of `D` only at the entry corner `c0` and the exit corner `c1`.
The lower part is bounded to the right and the upper part to the left. -/
def RoomEnds (G D : Set ℂ) (c0 c1 : ℂ) : Prop :=
  IsOpen G ∧ ∃ Glo Ghi : Set ℂ, G \ D ⊆ Glo ∪ Ghi ∧ Disjoint (closure Glo) (closure Ghi) ∧
    closure D ∩ closure Glo ⊆ {c0} ∧ closure D ∩ closure Ghi ⊆ {c1} ∧
    BddAbove (Complex.re '' Glo) ∧ BddBelow (Complex.re '' Ghi)

/-- A point of the closed band whose projection lies in the projected band lies in the band. -/
theorem mem_of_mem_closure {G : Set ℂ} {z w : ℂ} (hG : IsOpen G)
    (hinj : InjOn (fun u => Complex.exp u + z) G) (hw : w ∈ closure G)
    (hv : Complex.exp w + z ∈ (fun u => Complex.exp u + z) '' G) : w ∈ G := by
  by_contra hwG
  obtain ⟨g, hg, hgw⟩ := hv
  have he : Complex.exp g = Complex.exp w := add_right_cancel hgw
  have hne : w ≠ g := fun h => hwG (h ▸ hg)
  obtain ⟨N1, N2, hN1, hN2, hw1, hg2, hd⟩ := t2_separation hne
  have ho : IsOpen (Complex.exp '' (N2 ∩ G)) := Complex.isOpenMap_exp _ (hN2.inter hG)
  have hmem : w ∈ N1 ∩ Complex.exp ⁻¹' (Complex.exp '' (N2 ∩ G)) :=
    ⟨hw1, g, ⟨hg2, hg⟩, he⟩
  obtain ⟨y, ⟨hy1, g', ⟨hg'2, hg'G⟩, hg'y⟩, hyG⟩ :=
    mem_closure_iff.1 hw _ (hN1.inter (ho.preimage Complex.continuous_exp)) hmem
  have h1 : g' = y := hinj hg'G hyG (by
    show Complex.exp g' + z = Complex.exp y + z
    rw [hg'y])
  exact disjoint_left.1 hd hy1 (h1 ▸ hg'2)

/-- A preconnected image in the union of two disjoint closed sets that meets the complement of the
second lies in the first. -/
theorem image_subset_of_disjoint {F : ℝ → ℂ} {J : Set ℝ} (hJ : IsPreconnected J)
    (hF : ContinuousOn F J) {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hsub : F '' J ⊆ A ∪ B) (hne : ∃ t ∈ J, F t ∉ B) : F '' J ⊆ A := by
  have hc := hJ.image F hF
  intro y hy
  by_contra hyA
  obtain ⟨t, ht, htB⟩ := hne
  have htA : F t ∈ A := (hsub (mem_image_of_mem F ht)).resolve_right htB
  have hyB : y ∈ B := (hsub hy).resolve_left hyA
  obtain ⟨x, -, hxA, hxB⟩ := isPreconnected_closed_iff.1 hc A B hA hB hsub
    ⟨F t, mem_image_of_mem F ht, htA⟩ ⟨y, hy, hyB⟩
  exact disjoint_left.1 hd hxA hxB

/-- The lifted block of one room. -/
theorem lift_of_band {z : ℂ} {l : Lens} {a : Curve} {V G : Set ℂ} {c0 c1 : ℂ}
    (hDG : points l.dom ⊆ G) (hinj : InjOn (fun u => Complex.exp u + z) G)
    (hVG : (fun u => Complex.exp u + z) '' G = V)
    (hcpt : IsCompact (closure (points l.dom)))
    (hcomp : IsComp V (points (l.window z)))
    (htrace : pt '' V ⊆ a.trace)
    (hdense : unitInterval ⊆ closure {s : ℝ | s ∈ unitInterval ∧ a.run s ∈ pt '' V})
    (hconv : ∀ s ∈ l.hits z a, ∀ u ∈ l.hits z a, ∀ t ∈ Icc s u,
        a.run t ∈ pt '' V → a.run t ∈ onSphere (l.window z))
    (F : ℝ → ℂ) (hFc : ContinuousOn F (Ioo 0 1))
    (hFa : ∀ s ∈ Ioo (0:ℝ) 1, a.run s = pt (Complex.exp (F s) + z))
    (hFG : ∀ s ∈ Ioo (0:ℝ) 1, F s ∈ closure G) (ha0 : a.run 0 = pt z) (ha1 : a.run 1 = pole)
    (hends : RoomEnds G (points l.dom) c0 c1) (he0 : l.entry = packed c0)
    (he1 : l.exit = packed c1) :
    ∃ q p : RawCurve, (∀ u, q u ∈ closure l.room) ∧
      (∀ u, p u = translate z (expPacked (q u))) ∧ q 0 = l.entry ∧ q 1 = l.exit ∧
      Curve.ofRaw p = l.block z a := by
  obtain ⟨hG, Glo, Ghi, hsplit, hdis, hlo, hhi, hbdd, hbdd'⟩ := hends
  set D : Set ℂ := points l.dom with hD
  set φ : ℂ → ℂ := fun u => Complex.exp u + z with hφ
  set W : Set ℂ := points (l.window z) with hW
  have hDo : IsOpen D := l.dom.isOpen
  have hWD : W = φ '' D := by
    have hi : (fun x => x + z) '' l.physical = φ '' D := by
      show (fun x => x + z) '' (Complex.exp '' D) = _
      rw [image_image]
    have ho : IsOpen ((fun x => x + z) '' l.physical) :=
      (Homeomorph.addRight z).isOpenMap _ (Complex.isOpenMap_exp _ hDo)
    show interior ((fun x => x + z) '' l.physical) = _
    rw [ho.interior_eq, hi]
  have hWV : W ⊆ V := by
    obtain ⟨v, -, hWv⟩ := hcomp
    rw [hWv]; exact connectedComponentIn_subset _ _
  have hWne : W.Nonempty := by
    obtain ⟨v, hvV, hWv⟩ := hcomp
    exact ⟨v, by rw [hWv]; exact mem_connectedComponentIn hvV⟩
  have hrun := N17_2Window.continuous_run a
  have hmem : ∀ s, s ∈ l.hits z a ↔ s ∈ unitInterval ∧ a.run s ∈ pt '' W := fun _ => Iff.rfl
  have hreach : ∀ y ∈ pt '' W, ∃ s ∈ l.hits z a, a.run s = y := by
    intro y hy
    obtain ⟨s, hs, hsy⟩ := htrace (image_mono hWV hy)
    exact ⟨s, (hmem s).2 ⟨hs, by rw [hsy]; exact hy⟩, hsy⟩
  have hne : (l.hits z a).Nonempty := by
    obtain ⟨w, hw⟩ := hWne
    obtain ⟨s, hs, _⟩ := hreach (pt w) (mem_image_of_mem _ hw)
    exact ⟨s, hs⟩
  have hbb : BddBelow (l.hits z a) := ⟨0, fun s hs => ((hmem s).1 hs).1.1⟩
  have hba : BddAbove (l.hits z a) := ⟨1, fun s hs => ((hmem s).1 hs).1.2⟩
  set m := sInf (l.hits z a) with hm
  set M := sSup (l.hits z a) with hM
  have hsub : l.hits z a ⊆ Icc m M := fun s hs => ⟨csInf_le hbb hs, le_csSup hba hs⟩
  have hm0 : 0 ≤ m := le_csInf hne fun s hs => ((hmem s).1 hs).1.1
  have hM1 : M ≤ 1 := csSup_le hne fun s hs => ((hmem s).1 hs).1.2
  have hmM : m ≤ M := by
    obtain ⟨s, hs⟩ := hne
    exact (hsub hs).1.trans (hsub hs).2
  have hcl : closure (l.hits z a) = Icc m M := by
    refine Subset.antisymm (closure_minimal hsub isClosed_Icc) ?_
    rcases eq_or_lt_of_le hmM with heq | hlt
    · intro t ht
      obtain ⟨s, hs⟩ := hne
      have h1 := hsub hs
      rw [← heq] at h1 ht
      have h2 : s = t := by
        rw [le_antisymm h1.2 h1.1, le_antisymm ht.2 ht.1]
      exact subset_closure (h2 ▸ hs)
    · rw [← closure_Ioo hlt.ne]
      refine closure_minimal ?_ isClosed_closure
      intro t ht
      rw [mem_closure_iff]
      intro o ho hto
      have htI : t ∈ unitInterval := ⟨hm0.trans ht.1.le, ht.2.le.trans hM1⟩
      obtain ⟨d, ⟨hdo, hdm⟩, hdI, hdV⟩ :=
        mem_closure_iff.1 (hdense htI) (o ∩ Ioo m M) (ho.inter isOpen_Ioo) ⟨hto, ht⟩
      obtain ⟨s, hs, hsd⟩ := exists_lt_of_csInf_lt hne hdm.1
      obtain ⟨u, hu, hdu⟩ := exists_lt_of_lt_csSup hne hdm.2
      exact ⟨d, hdo, (hmem d).2 ⟨hdI, hconv s hs u hu d ⟨hsd.le, hdu.le⟩ hdV⟩⟩
  -- the room stays away from `z` and from `∞`
  set K : Set Sph := pt '' (φ '' closure D) with hK
  have hφc : Continuous φ := by fun_prop
  have hKc : IsClosed K :=
    ((hcpt.image hφc).image OnePoint.continuous_coe).isClosed
  have hHK : closure (l.hits z a) ⊆ a.run ⁻¹' K := by
    refine closure_minimal (fun s hs => ?_) (hKc.preimage hrun)
    have h1 := ((hmem s).1 hs).2
    rw [hWD] at h1
    exact image_mono (image_mono subset_closure) h1
  have hinK : ∀ s, a.run s ∈ K → a.run s ≠ pt z ∧ a.run s ≠ pole := by
    rintro s ⟨_, ⟨w, -, rfl⟩, hw⟩
    rw [← hw]
    refine ⟨fun h => ?_, OnePoint.coe_ne_infty _⟩
    have h1 : Complex.exp w + z = z := OnePoint.coe_injective h
    exact Complex.exp_ne_zero w (add_right_cancel (h1.trans (zero_add z).symm))
  have hmcl : m ∈ closure (l.hits z a) := by rw [hcl]; exact ⟨le_rfl, hmM⟩
  have hMcl : M ∈ closure (l.hits z a) := by rw [hcl]; exact ⟨hmM, le_rfl⟩
  have hmpos : 0 < m := by
    refine hm0.lt_of_ne fun h => (hinK m (hHK hmcl)).1 ?_
    rw [← h]; exact ha0
  have hMlt : M < 1 := by
    refine hM1.lt_of_ne fun h => (hinK M (hHK hMcl)).2 ?_
    rw [h]; exact ha1
  have hJ : Icc m M ⊆ Ioo (0:ℝ) 1 := fun s hs => ⟨hmpos.trans_le hs.1, hs.2.trans_lt hMlt⟩
  have hFat : ∀ s ∈ Ioo (0:ℝ) 1, ContinuousAt F s := fun s hs =>
    hFc.continuousAt (isOpen_Ioo.mem_nhds hs)
  have hGV : ∀ s ∈ Ioo (0:ℝ) 1, a.run s ∈ pt '' V → F s ∈ G := by
    intro s hs hv
    obtain ⟨v, hv, hve⟩ := hv
    rw [hFa s hs] at hve
    have h1 : v = Complex.exp (F s) + z := OnePoint.coe_injective hve
    exact mem_of_mem_closure hG hinj (hFG s hs) (by rw [hVG, ← h1]; exact hv)
  have hFD : ∀ s ∈ l.hits z a, F s ∈ D := by
    intro s hs
    have hs01 := hJ (hsub hs)
    have h1 := ((hmem s).1 hs).2
    have h2 : F s ∈ G := hGV s hs01 (image_mono hWV h1)
    rw [hWD, hFa s hs01] at h1
    obtain ⟨_, ⟨d, hd, rfl⟩, hde⟩ := h1
    have h3 : d = F s := hinj (hDG hd) h2 (OnePoint.coe_injective hde)
    exact h3 ▸ hd
  have hFcl : ∀ s ∈ Icc m M, F s ∈ closure D := by
    intro s hs
    have h1 : s ∈ closure (l.hits z a) := by rw [hcl]; exact hs
    exact ((hFat s (hJ hs)).continuousWithinAt).mem_closure h1 fun t ht => hFD t ht
  -- times outside the visit lie in the closure of the lower or of the upper part
  have hout : ∀ J : Set ℝ, IsOpen J → J ⊆ Ioo (0:ℝ) 1 → Disjoint J (l.hits z a) →
      F '' J ⊆ closure Glo ∪ closure Ghi := by
    rintro J hJo hJ1 hJd _ ⟨s, hs, rfl⟩
    rw [← closure_union]
    have hsI : s ∈ unitInterval := ⟨(hJ1 hs).1.le, (hJ1 hs).2.le⟩
    have h1 : s ∈ closure (J ∩ {t | t ∈ unitInterval ∧ a.run t ∈ pt '' V}) :=
      hJo.inter_closure ⟨hs, hdense hsI⟩
    refine ((hFat s (hJ1 hs)).continuousWithinAt).mem_closure h1 fun t ht => ?_
    have htG : F t ∈ G := hGV t (hJ1 ht.1) ht.2.2
    refine hsplit ⟨htG, fun htD => ?_⟩
    refine disjoint_left.1 hJd ht.1 ((hmem t).2 ⟨ht.2.1, ?_⟩)
    rw [hWD, hFa t (hJ1 ht.1)]
    exact mem_image_of_mem _ (mem_image_of_mem _ htD)
  -- the real part of the lift follows the modulus of the contour
  have hnorm : ∀ s ∈ Ioo (0:ℝ) 1, ‖(Complex.exp (F s) + z) - z‖ = Real.exp (F s).re := by
    intro s _
    rw [add_sub_cancel_right, Complex.norm_exp]
  have hstart : F m = c0 := by
    obtain ⟨B, hB⟩ := hbdd'
    have hex : ∃ t ∈ Ioo 0 m, F t ∉ closure Ghi := by
      have hGB : closure Ghi ⊆ {w : ℂ | B ≤ w.re} :=
        closure_minimal (fun w hw => hB (mem_image_of_mem _ hw))
          (isClosed_le continuous_const Complex.continuous_re)
      have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), a.run t ∈ pt '' Metric.ball z (Real.exp B) := by
        have ho : IsOpen (pt '' Metric.ball z (Real.exp B)) :=
          OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
        refine nhdsWithin_le_nhds (hrun.continuousAt.preimage_mem_nhds (ho.mem_nhds ?_))
        rw [ha0]
        exact mem_image_of_mem _ (Metric.mem_ball_self (Real.exp_pos _))
      have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 m := Ioo_mem_nhdsGT hmpos
      obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
      have ht01 : t ∈ Ioo (0:ℝ) 1 := ⟨ht2.1, ht2.2.trans_le (hmM.trans hM1)⟩
      refine ⟨t, ht2, fun h => ?_⟩
      obtain ⟨v, hv, hve⟩ := ht1
      rw [hFa t ht01] at hve
      have h3 : v = Complex.exp (F t) + z := OnePoint.coe_injective hve
      rw [h3, Metric.mem_ball, dist_eq_norm, hnorm t ht01, Real.exp_lt_exp] at hv
      exact absurd (hGB h) (not_le.2 hv)
    have hJ1 : Ioo 0 m ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_le (hmM.trans hM1)⟩
    have himg : F '' Ioo 0 m ⊆ closure Glo := by
      refine image_subset_of_disjoint isPreconnected_Ioo (hFc.mono hJ1) isClosed_closure
        isClosed_closure hdis (hout _ isOpen_Ioo hJ1 ?_) hex
      exact disjoint_left.2 fun t ht h => absurd (hsub h).1 (not_le.2 ht.2)
    have h1 : m ∈ closure (Ioo 0 m) := by
      rw [closure_Ioo hmpos.ne]; exact ⟨hmpos.le, le_rfl⟩
    have h2 : F m ∈ closure (closure Glo) :=
      ((hFat m (hJ ⟨le_rfl, hmM⟩)).continuousWithinAt).mem_closure h1
        fun t ht => himg (mem_image_of_mem _ ht)
    rw [closure_closure] at h2
    exact hlo ⟨hFcl m ⟨le_rfl, hmM⟩, h2⟩
  have hfinish : F M = c1 := by
    obtain ⟨B, hB⟩ := hbdd
    have hex : ∃ t ∈ Ioo M 1, F t ∉ closure Glo := by
      have hGB : closure Glo ⊆ {w : ℂ | w.re ≤ B} :=
        closure_minimal (fun w hw => hB (mem_image_of_mem _ hw))
          (isClosed_le Complex.continuous_re continuous_const)
      have h1 : ∀ᶠ t in 𝓝[<] (1:ℝ),
          a.run t ∈ (pt '' Metric.closedBall z (Real.exp B))ᶜ := by
        have ho : IsOpen (pt '' Metric.closedBall z (Real.exp B))ᶜ :=
          ((isCompact_closedBall z (Real.exp B)).image
            OnePoint.continuous_coe).isClosed.isOpen_compl
        refine nhdsWithin_le_nhds (hrun.continuousAt.preimage_mem_nhds (ho.mem_nhds ?_))
        rw [ha1]
        rintro ⟨v, -, hv⟩
        exact OnePoint.coe_ne_infty v hv
      have h2 : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ Ioo M 1 := Ioo_mem_nhdsLT hMlt
      obtain ⟨t, ht1, ht2⟩ := (h1.and h2).exists
      have ht01 : t ∈ Ioo (0:ℝ) 1 := ⟨(hm0.trans hmM).trans_lt ht2.1, ht2.2⟩
      refine ⟨t, ht2, fun h => ht1 ?_⟩
      rw [hFa t ht01]
      refine mem_image_of_mem _ ?_
      rw [Metric.mem_closedBall, dist_eq_norm, hnorm t ht01, Real.exp_le_exp]
      exact hGB h
    have hJ1 : Ioo M 1 ⊆ Ioo (0:ℝ) 1 := fun t ht => ⟨(hm0.trans hmM).trans_lt ht.1, ht.2⟩
    have himg : F '' Ioo M 1 ⊆ closure Ghi := by
      refine image_subset_of_disjoint isPreconnected_Ioo (hFc.mono hJ1) isClosed_closure
        isClosed_closure hdis.symm ?_ hex
      rw [union_comm]
      refine hout _ isOpen_Ioo hJ1 ?_
      exact disjoint_left.2 fun t ht h => absurd (hsub h).2 (not_le.2 ht.1)
    have h1 : M ∈ closure (Ioo M 1) := by
      rw [closure_Ioo hMlt.ne]; exact ⟨le_rfl, hMlt.le⟩
    have h2 : F M ∈ closure (closure Ghi) :=
      ((hFat M (hJ ⟨hmM, le_rfl⟩)).continuousWithinAt).mem_closure h1
        fun t ht => himg (mem_image_of_mem _ ht)
    rw [closure_closure] at h2
    exact hhi ⟨hFcl M ⟨hmM, le_rfl⟩, h2⟩
  -- the lifted block
  set τ : unitInterval → ℝ := fun u => m + (M - m) * (u:ℝ) with hτ
  have hτc : Continuous τ := by fun_prop
  have hτm : ∀ u, τ u ∈ Icc m M := by
    intro u
    have h0 := u.2.1
    have h1 := u.2.2
    have h2 : 0 ≤ M - m := sub_nonneg.2 hmM
    exact ⟨le_add_of_nonneg_right (mul_nonneg h2 h0),
      by have := mul_le_of_le_one_right h2 h1; show m + (M - m) * (u:ℝ) ≤ M; linarith⟩
  have hFτ : Continuous fun u => F (τ u) :=
    hFc.comp_continuous hτc fun u => hJ (hτm u)
  let q : RawCurve := ⟨fun u => packed (F (τ u)), continuous_packed'.comp hFτ⟩
  let p : RawCurve := ⟨fun u => a.run (τ u), hrun.comp hτc⟩
  refine ⟨q, p, fun u => ?_, fun u => ?_, ?_, ?_, ?_⟩
  · exact image_closure_subset_closure_image continuous_packed'
      (mem_image_of_mem _ (hFcl _ (hτm u)))
  · show a.run (τ u) = translate z (expPacked (packed (F (τ u))))
    rw [translate_expPacked_packed, hFa _ (hJ (hτm u))]
  · show packed (F (τ 0)) = l.entry
    have h0 : τ 0 = m := by simp [hτ]
    rw [h0, hstart, he0]
  · show packed (F (τ 1)) = l.exit
    have h1 : τ 1 = M := by simp [hτ]
    rw [h1, hfinish, he1]
  · show Curve.ofRaw p = Curve.ofFun fun s => a.run (m + (M - m) * s)
    exact (N1_2.ofFun_eq_ofRaw fun _ => rfl).symm

/-- A lift of the half contour in logarithmic contour time gives a lift along the normalized
curve, with the same values. -/
theorem run_lift {c : Contour} (hc : c.atArea) (z : ℂ) (e : Side) (f : ℝ → ℂ)
    (hf : Continuous f)
    (hfe : ∀ t, Complex.exp (f t) + z = c.η (c.through z + e.sign * Real.exp t))
    (S : Set ℂ) (hfS : ∀ t, f t ∈ S) :
    ∃ F : ℝ → ℂ, ContinuousOn F (Ioo 0 1) ∧
      (∀ s ∈ Ioo (0:ℝ) 1, (c.outward z e).run s = pt (Complex.exp (F s) + z)) ∧
      (∀ s ∈ Ioo (0:ℝ) 1, F s ∈ S) ∧ (c.outward z e).run 0 = pt z ∧
      (c.outward z e).run 1 = pole := by
  have hσ : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  have hcont := continuousOn_sideRun hc.1 z hσ
  let p : RawCurve := ⟨fun u => sideRun c z e.sign u, hcont.restrict⟩
  have hp : c.outward z e = Curve.ofRaw p := by
    rw [outward_eq]
    exact N1_2.ofFun_eq_ofRaw fun _ => rfl
  have hp1 : ∀ u : unitInterval, (u:ℝ) < 1 →
      p u = pt (c.η (c.through z + e.sign * ((u:ℝ)/(1-(u:ℝ))))) := by
    intro u hu
    change sideRun c z e.sign u = _
    rw [mul_div_assoc']
    exact if_pos hu
  have hthrough : c.η (c.through z) = z := by
    have hcl : IsClosed (c.η ⁻¹' {z}) := isClosed_singleton.preimage hc.1.1
    have hne : (c.η ⁻¹' {z}).Nonempty := hc.2.1 z
    have hbdd : BddBelow (c.η ⁻¹' {z}) := by
      have ho : IsOpen (pt '' {z})ᶜ :=
        (isCompact_singleton.image OnePoint.continuous_coe).isClosed.isOpen_compl
      have h1 : (pt '' {z})ᶜ ∈ 𝓝 (pole : Sph) := by
        refine ho.mem_nhds ?_
        rintro ⟨v, -, hv⟩
        exact OnePoint.coe_ne_infty v hv
      obtain ⟨N, hN⟩ := eventually_atBot.1 (hc.1.2.1.eventually h1)
      refine ⟨N, fun t ht => ?_⟩
      by_contra h
      exact hN t (not_le.1 h).le ⟨z, rfl, congrArg pt (show c.η t = z from ht).symm⟩
    exact hcl.csInf_mem hne hbdd
  have h00 : p 0 = pt z := by
    rw [hp1 0 (by norm_num)]
    have : ((0 : unitInterval) : ℝ) = 0 := rfl
    rw [this, zero_div, mul_zero, add_zero, hthrough]
  have h11 : p 1 = pole := by
    change sideRun c z e.sign 1 = _
    exact if_neg (lt_irrefl _)
  have h01 : p 0 ≠ p 1 := by
    rw [h00, h11]; exact OnePoint.coe_ne_infty _
  have hL : 0 < Curve.clock p 1 := N15_1.clock_pos_of h01
  -- the clock is injective
  have hinj : Function.Injective (N4_3Rep.Phi p) := by
    have key : ∀ u v : unitInterval, u < v → N4_3Rep.Phi p u ≠ N4_3Rep.Phi p v := by
      intro u v huv h
      have hconst : ∀ w : unitInterval, u ≤ w → w ≤ v → p w = p u := by
        intro w h1 h2
        refine (N4_3Rep.eq_of_Phi_eq p hL (le_antisymm (N4_3Rep.Phi_mono p h1) ?_)).symm
        rw [h]; exact N4_3Rep.Phi_mono p h2
      have hv1 : (v:ℝ) < 1 := by
        refine v.2.2.lt_of_ne fun h1 => ?_
        have h2 : v = 1 := Subtype.ext h1
        have h3 := hconst v huv.le le_rfl
        rw [h2, h11, hp1 u (show (u:ℝ) < 1 from h1 ▸ huv)] at h3
        exact OnePoint.infty_ne_coe _ h3
      have hu1 : (u:ℝ) < 1 := (show (u:ℝ) < v from huv).trans hv1
      set tu : ℝ := (u:ℝ)/(1-(u:ℝ)) with htu
      set tv : ℝ := (v:ℝ)/(1-(v:ℝ)) with htv
      have hlt : tu < tv := by
        rw [htu, htv, div_lt_div_iff₀ (by linarith) (by linarith)]
        have : (u:ℝ) < v := huv
        nlinarith
      have htu0 : 0 ≤ tu := div_nonneg u.2.1 (by linarith)
      have hrep : ∀ t ∈ Icc tu tv, c.η (c.through z + e.sign * t) = c.η (c.through z + e.sign * tu) := by
        intro t ht
        have ht0 : 0 ≤ t := htu0.trans ht.1
        have h1t : (0:ℝ) < 1+t := by linarith
        let w : unitInterval := ⟨t/(1+t), div_nonneg ht0 h1t.le, (div_le_one h1t).2 (by linarith)⟩
        have hw1 : (w:ℝ) < 1 := (div_lt_one h1t).2 (by linarith)
        have hwt : (w:ℝ)/(1-(w:ℝ)) = t := by
          show t/(1+t)/(1-t/(1+t)) = t
          have h2 : 1 - t/(1+t) = 1/(1+t) := by
            rw [eq_div_iff h1t.ne', sub_mul, one_mul, div_mul_cancel₀ _ h1t.ne']
            ring
          rw [h2]
          field_simp
        have huw : u ≤ w := by
          show (u:ℝ) ≤ t/(1+t)
          rw [le_div_iff₀ h1t]
          have := ht.1
          rw [htu, div_le_iff₀ (by linarith)] at this
          nlinarith
        have hwv : w ≤ v := by
          show t/(1+t) ≤ (v:ℝ)
          rw [div_le_iff₀ h1t]
          have := ht.2
          rw [htv, le_div_iff₀ (by linarith)] at this
          nlinarith
        have h3 := hconst w huw hwv
        rw [hp1 w hw1, hp1 u hu1, hwt] at h3
        exact OnePoint.coe_injective h3
      have harea : ∀ x y : ℝ, x < y →
          (∀ s ∈ Icc x y, c.η s = c.η (c.through z + e.sign * tu)) → False := by
        intro x y hxy hxs
        have h1 : c.interval x y ⊆ {c.η (c.through z + e.sign * tu)} := by
          rintro _ ⟨s, hs, rfl⟩
          exact hxs s hs
        have h2 := MeasureTheory.measure_mono_null h1
          (MeasureTheory.measure_singleton (μ := MeasureTheory.volume) _)
        rw [hc.2.2 x y hxy.le, ENNReal.ofReal_eq_zero] at h2
        linarith
      rcases hσ with hs | hs
      · refine harea (c.through z + tu) (c.through z + tv) (by linarith) fun s hs' => ?_
        have h1 := hrep (s - c.through z) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
        have h2 : c.through z + e.sign * (s - c.through z) = s := by rw [hs]; ring
        rwa [h2] at h1
      · refine harea (c.through z - tv) (c.through z - tu) (by linarith) fun s hs' => ?_
        have h1 := hrep (c.through z - s) ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
        have h2 : c.through z + e.sign * (c.through z - s) = s := by rw [hs]; ring
        rwa [h2] at h1
    intro u v h
    rcases lt_trichotomy u v with h' | h' | h'
    · exact absurd h (key u v h')
    · exact h'
    · exact absurd h.symm (key v u h')
  let E : unitInterval ≃ unitInterval :=
    Equiv.ofBijective _ ⟨hinj, N4_3Rep.Phi_surj p hL⟩
  let ψ := Continuous.homeoOfEquivCompactToT2 (f := E) (N4_3Rep.Phi_continuous p)
  have hPψ : ∀ s, N4_3Rep.Phi p (ψ.symm s) = s := fun s => ψ.apply_symm_apply s
  set w : ℝ → ℝ := fun s => (ψ.symm (projIcc 0 1 zero_le_one s) : ℝ) with hw
  have hwc : Continuous w :=
    continuous_subtype_val.comp (ψ.symm.continuous.comp continuous_projIcc)
  have hrunw : ∀ s ∈ unitInterval, (c.outward z e).run s = p (ψ.symm (projIcc 0 1 zero_le_one s)) := by
    intro s hs
    have h1 : (N4_3Rep.Phi p (ψ.symm (projIcc 0 1 zero_le_one s)) : ℝ) = s := by
      rw [hPψ, projIcc_of_mem _ hs]
    have h2 := N15_1.run_ofRaw_Phi hL (ψ.symm (projIcc 0 1 zero_le_one s))
    rw [h1] at h2
    rw [hp]; exact h2
  have hψ0 : ψ.symm 0 = 0 := hinj (by rw [hPψ, N4_3Rep.Phi_zero p hL])
  have hψ1 : ψ.symm 1 = 1 := hinj (by rw [hPψ, N4_3Rep.Phi_one p hL])
  have hw01 : ∀ s ∈ Ioo (0:ℝ) 1, w s ∈ Ioo (0:ℝ) 1 := by
    intro s hs
    have hsI : s ∈ unitInterval := ⟨hs.1.le, hs.2.le⟩
    have hx : projIcc (0:ℝ) 1 zero_le_one s = ⟨s, hsI⟩ := projIcc_of_mem _ hsI
    have hne : ∀ b : unitInterval, ψ.symm b = b → s ≠ b →
        ψ.symm ⟨s, hsI⟩ ≠ b := by
      intro b hb hsb h
      refine hsb (congrArg Subtype.val (ψ.symm.injective (h.trans hb.symm)))
    have h0 := hne 0 hψ0 hs.1.ne'
    have h1 := hne 1 hψ1 hs.2.ne
    simp only [hw, hx]
    exact ⟨(ψ.symm _).2.1.lt_of_ne fun h => h0 (Subtype.ext h.symm),
      (ψ.symm _).2.2.lt_of_ne fun h => h1 (Subtype.ext h)⟩
  set T : ℝ → ℝ := fun s => w s / (1 - w s) with hT
  have hT0 : ∀ s ∈ Ioo (0:ℝ) 1, 0 < T s := fun s hs =>
    div_pos (hw01 s hs).1 (sub_pos.2 (hw01 s hs).2)
  refine ⟨fun s => f (Real.log (T s)), ?_, fun s hs => ?_, fun s _ => hfS _, ?_, ?_⟩
  · refine hf.comp_continuousOn (ContinuousOn.log ?_ fun s hs => (hT0 s hs).ne')
    exact hwc.continuousOn.div (continuousOn_const.sub hwc.continuousOn) fun s hs =>
      (sub_pos.2 (hw01 s hs).2).ne'
  · rw [hrunw s ⟨hs.1.le, hs.2.le⟩, hp1 _ (hw01 s hs).2, hfe, Real.exp_log (hT0 s hs)]
  · have h0 : projIcc (0:ℝ) 1 zero_le_one (0:ℝ) = 0 := projIcc_left zero_le_one
    rw [hrunw 0 unitInterval.zero_mem, h0, hψ0, h00]
  · have h1 : projIcc (0:ℝ) 1 zero_le_one (1:ℝ) = 1 := projIcc_right zero_le_one
    rw [hrunw 1 unitInterval.one_mem, h1, hψ1, h11]

end IGBlueprint.Lib.N34_4
