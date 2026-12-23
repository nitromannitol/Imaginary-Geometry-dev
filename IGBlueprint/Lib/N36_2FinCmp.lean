import IGBlueprint.Lib.N36_2FinBlk
import IGBlueprint.Lib.SphereTopology

/-!
# Node 36.2, step `BlockStep`: the blocks

`pull`: the coordinates of a connected set in the disk are connected. `exists_cpt`: two points of a component are in a compact
connected subset. `cvx_comp`: the traversal visits each component of the rest of the half-plane without interruption.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N36_2Fin

open IGBlueprint IGBlueprint.Lib.N34_5Fin

local notation "I" => unitInterval

theorem open_half : IsOpen half := OnePoint.isOpenEmbedding_coe.isOpenMap _ openH

/-- **The coordinates of a connected set are connected.** -/
theorem pull {f : SphereMap} {V : Set Sph} (h : IsUniformization f half V) (hV : pole ∉ V)
    {Q : Set Sph} (hQ : IsPreconnected Q) (hQV : Q ⊆ V) : IsPreconnected (half ∩ f ⁻¹' Q) := by
  have hb := h.2.2.1
  have hi : Function.Injective (half.domRestrict f) := injOn_iff_injective.1 hb.injOn
  have ho : IsOpenMap (half.domRestrict f) := by
    intro O hO
    have h1 : IsOpen (Subtype.val '' O : Set Sph) := open_half.isOpenMap_subtype_val _ hO
    have h2 : half.domRestrict f '' O = f '' (pt '' (pt ⁻¹' (Subtype.val '' O))) := by
      have : pt '' (pt ⁻¹' (Subtype.val '' O : Set Sph)) = Subtype.val '' O := by
        refine image_preimage_eq_of_subset ?_
        rintro _ ⟨⟨_, w, -, rfl⟩, -, rfl⟩
        exact ⟨w, rfl⟩
      rw [this, image_image]; rfl
    rw [h2]
    refine open_img h hV (h1.preimage OnePoint.continuous_coe) ?_
    rintro w ⟨⟨_, hx⟩, -, rfl⟩
    exact half_mem.1 hx
  have h3 : IsPreconnected (half.domRestrict f ⁻¹' Q) := hQ.preimage_of_isOpenMap hi ho fun x hx => by
    obtain ⟨y, hy, e⟩ := hb.surjOn (hQV hx)
    exact ⟨⟨y, hy⟩, e⟩
  have h4 := h3.image _ continuous_subtype_val.continuousOn
  have h5 : Subtype.val '' (half.domRestrict f ⁻¹' Q) = half ∩ f ⁻¹' Q := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩
  rwa [h5] at h4

/-- Two points of an open connected set of the half-plane are in a compact connected subset. -/
theorem exists_cpt {V : Set Sph} (hV : IsOpen V) (hc : IsPreconnected V) (hh : V ⊆ half) {a b : Sph} (ha : a ∈ V) (hb : b ∈ V) :
    ∃ P ⊆ V, IsCompact P ∧ IsPreconnected P ∧ a ∈ P ∧ b ∈ P := by
  have h0 : V ⊆ range pt := hh.trans (image_subset_range _ _)
  have h1 : IsPreconnected (pt ⁻¹' V) :=
    hc.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap h0
  obtain ⟨a, rfl⟩ := h0 ha
  obtain ⟨b, rfl⟩ := h0 hb
  have h2 : IsPathConnected (pt ⁻¹' V) := (hV.preimage OnePoint.continuous_coe).isConnected_iff_isPathConnected.1 ⟨⟨a, ha⟩, h1⟩
  obtain ⟨γ, hγ⟩ := h2.joinedIn a ha b hb
  refine ⟨range (pt ∘ γ), ?_, isCompact_range (OnePoint.continuous_coe.comp γ.continuous),
    isPreconnected_range (OnePoint.continuous_coe.comp γ.continuous), ⟨0, congrArg pt γ.source⟩, ⟨1, congrArg pt γ.target⟩⟩
  rintro _ ⟨t, rfl⟩
  exact hγ t

theorem trace_zero (A : Curve) {s : ℝ} (hs : s ∈ I) : (A.part 0 s).trace = A.run '' Icc 0 s := N15_1.trace_part A le_rfl hs.1 hs.2

theorem rem_open (A : Curve) {s : ℝ} (hs : s ∈ I) : IsOpen (A.remaining half s) := by
  unfold Curve.remaining
  rw [trace_zero A hs]
  exact open_half.sdiff (isCompact_Icc.image (cont A)).isClosed

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → Ray} {c : Contour} {i m n : ℕ} {l : Lens} {g : I → I} {y y' : ℂ}

/-- **The traversal visits each component of the rest of the half-plane without interruption.** -/
theorem cvx_comp (hS : Sites q u) (G : Geo k q L R c) (hl : l.atWalls k (wls (L i) (R i)) .right)
    (K : Lnk (tvl c q i l) (l.chartAt (q i)) (fw c (q i)) (vis l (q i)) g)
    (hu : IsUniformization (l.chartAt (q i)) half (vis l (q i))) {s : ℝ} (hs : s ∈ I) (hs1 : s < 1) {V : Set Sph}
    (hV : IsComp ((tvl c q i l).remaining half s) V) : Cvx {t : I | (tvl c q i l).run t ∈ V} := by
  set A := tvl c q i l with hA
  set f := l.chartAt (q i) with hf
  obtain ⟨x₀, hx₀, hVe⟩ := hV
  have oV : IsOpen V := hVe ▸ (rem_open A hs).connectedComponentIn
  have cV : IsPreconnected V := hVe ▸ isPreconnected_connectedComponentIn
  have sV : V ⊆ half \ A.run '' Icc 0 s := by
    rw [← trace_zero A hs, hVe]; exact connectedComponentIn_subset _ _
  refine cvx_iff.2 fun a ha b hb x y h1 h2 h3 => ?_
  obtain ⟨P, hPV, cP, pP, haP, hbP⟩ := exists_cpt oV cV (sV.trans sdiff_subset) ha hb
  -- a mark after `s` before which the curve is not in `P`
  have h4 : ∀ᶠ t in 𝓝 s, A.run t ∉ P :=
    (N36_2Fin.cont A).continuousAt.eventually_mem (cP.isClosed.isOpen_compl.mem_nhds fun h => (sV (hPV h)).2 ⟨s, ⟨hs.1, le_rfl⟩, rfl⟩)
  obtain ⟨ε, hε, h5⟩ := Metric.eventually_nhds_iff.1 h4
  have h6 : ∃ t : ℝ, s < t ∧ t < s + ε ∧ ∃ m y, At l (q i) (q m) y ∧ t ∈ A.times (pt y) := by
    have h7 : s < min 1 (s+ε) := lt_min hs1 (by linarith)
    obtain ⟨r, h8, h9⟩ := exists_between h7
    obtain ⟨t, ht, h10⟩ := mem_closure_iff.1 (mark_times G K ⟨hs.1.trans h8.le, (h9.trans_le (min_le_left _ _)).le⟩)
      (Ioo s (min 1 (s+ε))) isOpen_Ioo ⟨h8, h9⟩
    exact ⟨t, ht.1, ht.2.trans_le (min_le_right _ _), h10⟩
  obtain ⟨t₀, t1, t2, m, w, hw, ht₀⟩ := h6
  have hlt := later hS G hl (at_mem hw K)
  have hg : (g ⟨t₀, ht₀.1⟩ : ℝ) = um c (q i) (q m) := (at_iff hS G hl K hw ⟨t₀, ht₀.1⟩).1 ht₀
  have h7 : ∀ t ∈ Icc 0 t₀, A.run t ∉ P := fun t ht hP => by
    rcases le_or_gt t s with h8 | h8
    · exact (sV (hPV hP)).2 ⟨t, ⟨ht.1, h8⟩, rfl⟩
    · exact h5 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2]) hP
  -- the image of `P` is in one component of the future of the mark
  set O := (c.η '' Iic (c.through (q m)))ᶜ with hO
  set Oi := (c.η '' Iic (c.through (q i)))ᶜ with hOi
  have hOO : O ⊆ Oi := compl_subset_compl.2 (image_mono (Iic_subset_Iic.2 hlt.le))
  have hD : IsComp Oi (points (l.window (q i))) := by
    rw [hOi, ← G.future hS i]; exact G.prj_comp i hl
  have hDO : points (l.window (q i)) ⊆ Oi := by obtain ⟨z, -, h⟩ := hD; rw [h]; exact connectedComponentIn_subset _ _
  have hPD : ∀ p ∈ P, ∃ v ∈ points (l.window (q i)), pt v = f p := fun p hp => K.bij.mapsTo (sV (hPV hp)).1
  have hPO : ∀ v, pt v ∈ f '' P → v ∈ O := by
    rintro v ⟨p, hp, e⟩ ⟨r, hr, rfl⟩
    obtain ⟨v', hv', e'⟩ := hPD p hp
    have e1 : v' = c.η r := OnePoint.coe_injective (e'.trans e)
    subst e1
    have h8 : c.through (q i) < r := by
      by_contra hn
      exact hDO hv' ⟨r, not_lt.1 hn, rfl⟩
    have h9 : 0 ≤ r - c.through (q i) := by linarith
    obtain ⟨t, h10, h11⟩ := K.hit (sV (hPV hp)).1 (u := ⟨_, (usr_mem h9).1⟩) ((fw_usr h8.le).trans e')
    refine h7 t ⟨t.2.1, ?_⟩ (h11 ▸ hp)
    have h12 : g t ≤ g ⟨t₀, ht₀.1⟩ := by
      show (g t : ℝ) ≤ g ⟨t₀, ht₀.1⟩
      rw [hg, h10]
      rcases (show r ≤ _ from hr).lt_or_eq with h13 | h13
      · exact (usr_lt h9 (by linarith)).le
      · show usr _ ≤ usr _
        rw [h13]
    exact K.mono.le_iff_le.1 h12
  obtain ⟨v₀, hv₀, ev⟩ := hPD _ haP
  have hv₀O : v₀ ∈ O := hPO v₀ ⟨_, haP, ev.symm⟩
  set U := connectedComponentIn O v₀ with hU
  have hUD : U ⊆ points (l.window (q i)) := comp_inter hD hOO hv₀
  have hUO : U ⊆ O := connectedComponentIn_subset _ _
  have hPU : ∀ p ∈ P, f p ∈ pt '' U := by
    have h8 : IsPreconnected (f '' P) := pP.image _ (K.cf.mono ((hPV.trans (sV.trans sdiff_subset)).trans subset_closure))
    have h9 : IsPreconnected (pt ⁻¹' (f '' P)) :=
      h8.preimage_of_isOpenMap OnePoint.coe_injective OnePoint.isOpenEmbedding_coe.isOpenMap (by
        rintro _ ⟨p, hp, rfl⟩
        obtain ⟨v, -, e⟩ := hPD p hp
        exact ⟨v, e⟩)
    have h10 := h9.subset_connectedComponentIn (x := v₀) ⟨_, haP, ev.symm⟩ fun v hv => hPO v hv
    intro p hp
    obtain ⟨v, -, e⟩ := hPD p hp
    exact ⟨v, h10 ⟨p, hp, e.symm⟩, e⟩
  -- the visits of the component
  have hc : Cvx {v : I | fw c (q i) v ∈ pt '' U} :=
    shift hlt.le (disjoint_left.2 fun v hv h => hUO hv h) (cvx_fut G m (by rw [G.future hS m]; exact ⟨v₀, hv₀O, rfl⟩))
  obtain ⟨v, hv, h8, h9⟩ := cvx_iff.1 hc (g a) (by show fw c (q i) (g a) ∈ pt '' U; rw [← K.eq]; exact hPU _ haP) (g b)
    (by show fw c (q i) (g b) ∈ pt '' U; rw [← K.eq]; exact hPU _ hbP) (g x) (g y) (K.mono h1) (K.mono h2) (K.mono h3)
  obtain ⟨t, rfl⟩ := K.ran v (image_mono hUD hv)
  refine ⟨t, ?_, K.mono.lt_iff_lt.1 h8, K.mono.lt_iff_lt.1 h9⟩
  have h10 : IsPreconnected (half ∩ f ⁻¹' (pt '' U)) :=
    pull hu (pole_vis _) (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn) (image_mono hUD)
  have h11 : half ∩ f ⁻¹' (pt '' U) ⊆ A.remaining half s := by
    rintro x ⟨hx, v, hv, e⟩
    refine ⟨hx, ?_⟩
    rw [trace_zero A hs]
    rintro ⟨r, hr, rfl⟩
    have hr1 : r ∈ I := ⟨hr.1, hr.2.trans hs.2⟩
    have h12 : g ⟨r, hr1⟩ < g ⟨t₀, ht₀.1⟩ := K.mono (show r < t₀ from hr.2.trans_lt t1)
    have h13 : (g ⟨r, hr1⟩ : ℝ) < um c (q i) (q m) := hg ▸ h12
    have h14 : (g ⟨r, hr1⟩ : ℝ) < 1 := lt_of_lt_of_le h13 (um_mem hlt.le).2
    have h15 := K.eq ⟨r, hr1⟩
    rw [fw_lt h14] at h15
    have h16 := OnePoint.coe_injective (e.trans h15)
    refine hUO hv ⟨_, ?_, h16.symm⟩
    have h17 := inv_nonneg (g ⟨r, hr1⟩).2.1 h14
    rw [← inv_usr h14] at h13
    have := (usr_lt_iff h17 (sub_nonneg.2 hlt.le)).1 h13
    show c.through (q i) + _ ≤ c.through (q m)
    linarith
  have haV : A.run a ∈ connectedComponentIn (A.remaining half s) x₀ := hVe ▸ ha
  have h12 := h10.subset_connectedComponentIn (x := A.run a) ⟨(sV ha).1, hPU _ haP⟩ h11
  rw [← connectedComponentIn_eq haV, ← hVe] at h12
  exact h12 ⟨K.bd _ (K.run_mem t) (by rw [K.eq]; exact image_mono hUD hv), by show f (A.run t) ∈ pt '' U; rw [K.eq]; exact hv⟩

end IGBlueprint.Lib.N36_2Fin
