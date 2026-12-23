import IGBlueprint.Lib.N53_4FinNea
import IGBlueprint.Lib.N53_2FinTra

/-!
# Node 53.4: the marked cut and the concatenated path

`cut_data`: the raw past of a marked cut in the section `m` is the path up to the time of the cut, moved by `m` sheets, and the domain at zero
is the domain of the projected path at this time.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N53_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N36_2Fin (dl dk)

/-- The exponential map on the closed strip in packed coordinates. -/
theorem exp_cont {A : Set Sph} (h : A ⊆ insert (pt 1) (range packed)) : ContinuousOn expPacked A := by
  have h1 : ContinuousOn expPacked (pt '' {w | w ∈ N29_5Fin.Diam ∨ w = 1 ∨ w = -1}) := by
    rintro _ ⟨w, hw, rfl⟩
    have h2 := N42_4Fin.expPacked_cont w hw
    have h3 := OnePoint.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq {w : ℂ | w ∈ N29_5Fin.Diam ∨ w = 1 ∨ w = -1} w
    show Tendsto _ (𝓝[(fun w : ℂ => (w : OnePoint ℂ)) '' _] (w : OnePoint ℂ)) _
    rw [← h3]
    exact h2
  refine h1.mono fun x hx => ?_
  rcases h hx with rfl | ⟨z, rfl⟩
  · exact ⟨1, .inr (.inl rfl), rfl⟩
  · exact ⟨N29_5Fin.pk z, .inl (N29_5Fin.pk_mem z), rfl⟩

/-- The component of the origin on the sphere, for a set with the pole. -/
theorem zero_img {A : Set Sph} {Y : Set ℂ} (h : ∀ w : ℂ, pt w ∈ A ↔ w ∈ Y) (hp : pole ∈ A) (h0 : (0 : ℂ) ∉ Y) :
    pt '' connectedComponentIn Yᶜ 0 = zeroComponent A := by
  refine subset_antisymm ?_ ?_
  · refine (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn h0)) ?_
    rintro _ ⟨w, hw, rfl⟩ h2
    exact connectedComponentIn_subset _ _ hw ((h w).1 h2)
  · have h2 : zeroComponent A ⊆ range pt := fun x hx => by
      have h3 : x ∉ A := connectedComponentIn_subset _ _ hx
      obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (show x ≠ pole from fun e => h3 (e ▸ hp))
      exact ⟨w, hw⟩
    have h3 : pt '' (pt ⁻¹' zeroComponent A) = zeroComponent A := image_preimage_eq_of_subset h2
    have h4 : IsPreconnected (pt ⁻¹' zeroComponent A) := by
      refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
      show IsPreconnected (pt '' _)
      rw [h3]; exact isPreconnected_connectedComponentIn
    rw [← h3]
    refine image_mono (h4.subset_connectedComponentIn ?_ fun w hw h5 => ?_)
    · exact mem_connectedComponentIn (fun h5 => h0 ((h 0).1 h5))
    · exact connectedComponentIn_subset _ _ hw ((h w).2 h5)

theorem zero_comp {A : Set Sph} {Y : Set ℂ} (h : ∀ w : ℂ, pt w ∈ A ↔ w ∈ Y) (hp : pole ∈ A) (h0 : (0 : ℂ) ∉ Y) {U : Window}
    (hU : zeroComponent A = onSphere U) : points U = connectedComponentIn Yᶜ 0 := by
  have h1 := zero_img h hp h0
  have h5 : pt '' points U = pt '' connectedComponentIn Yᶜ 0 := by rw [h1, hU]; rfl
  exact image_injective.2 OnePoint.coe_injective h5

/-- The marked cut in the section `m`, seen from the path `S`. -/
structure Cut (K : ℝ) (p : Seed) (h : WPField p.r) (m : ℤ) (c : ThinCut) (U : Window) (T : Set Lens) (φ : Lens → ℝ → ℝ) (S : ℝ → ℂ) (L : Lens) : Prop where
  str : Str' K p h.rep T φ S
  mem : L ∈ T
  stop : c.stop ∈ Ioo (0:ℝ) 1
  chord : c.chord = crd K p h.rep L
  chart : ∀ x ∈ closure half, c.C x = packed (deck m (Gl L x))
  raw : c.raw.trace = insert (pt 1) (packed '' (deck m '' (S '' Iic (φ L c.stop))))
  dom : points U = (prj S).dom (φ L c.stop)

theorem cut_data {K : ℝ} {G : HGraph} {p : Seed} {z : SeedList} {h : WPField p.r} (hK : narrow K) (hp : p.sector K) (H : Fld K G p z h) {m : ℤ} {u : ℂ}
    (hc : N53_1Fin.valid G ⟨K, p, shift h.rep (m * p.r), u⟩) :
    ∃ T φ S L, Cut K p h m ⟨K, p, shift h.rep (m * p.r), u⟩ (N53_1Fin.dom G ⟨K, p, shift h.rep (m * p.r), u⟩) T φ S L := by
  set c : ThinCut := ⟨K, p, shift h.rep (m * p.r), u⟩ with hcd
  obtain ⟨T, φ, S, R⟩ := H.str hK
  obtain ⟨h1, h2⟩ := H.sct.shf m
  have hsh := shape_shf H.sct.shape h1 h2
  have hB : ∀ l ∈ T, crd K p (shift h.rep (m * p.r)) (dl l m) = crd K p h.rep l := fun l hl => N48_6Fin.crd_shf H.sct.shape (R.occ l hl).1 m _
  have R' := R.run.deck h1 h2 hB
  have hT : ∀ l ∈ {l | dl l (-m) ∈ T}, l.occupied c.p c.d ∧ l.scaled := fun l hl => by
    have h3 := occ_shf H.sct.shape h1 h2 (R.occ _ hl).1
    have h4 := (N36_2Fin.scaled_dl (j := m)).2 (R.occ _ hl).2
    rw [dl_neg'] at h3 h4
    exact ⟨h3, h4⟩
  have hlow : c.X = strip fun s => deck m (S s) := by
    have := (N48_6Fin.stg_of H.sct R.occ R.run).eq m
    exact this
  obtain ⟨g1, g2, -, -, g3, -, -, -, -, -, g4, -, -⟩ := hc
  obtain ⟨l, hl, -, a2, a3, a4⟩ := N53_2Fin.raw_tr c hsh R' hT hlow g1 g2 (hp.2.1) g3
  have hv : (dl l (-m)).valid := (R.run.inc _ hl).1
  have hcp := R.run.cpt _ hl
  have e0 : dl (dl l (-m)) m = l := dl_neg' l m
  have key : c.raw.trace = insert (pt 1) (packed '' (deck m '' (S '' Iic (φ (dl l (-m)) c.stop)))) := by
    rw [a4]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases hq.1.eq_or_lt with h0 | h0
      · subst h0; left; show pt (stp _ 0) = _; rw [stp_zero]
      · have hq' : q ∈ Ioo (0:ℝ) 1 := ⟨h0, hq.2.trans_lt (sig_mem _).2⟩
        right
        refine ⟨_, ⟨_, ⟨N29_5Fin.lt q, ?_, rfl⟩, rfl⟩, ?_⟩
        · have h5 := hq.2; rw [← sig_lt hq'] at h5
          exact Real.sigmoid_le_iff.1 h5
        · show _ = pt (stp _ q); rw [stp_mid _ hq']; rfl
    · rintro (rfl | ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩)
      · exact ⟨0, ⟨le_rfl, Real.sigmoid_nonneg _⟩, by show pt (stp _ 0) = _; rw [stp_zero]⟩
      · exact ⟨Real.sigmoid t, ⟨Real.sigmoid_nonneg _, Real.sigmoid_monotone ht⟩, by show pt (stp _ _) = _; rw [stp_sig]; rfl⟩
  refine ⟨T, φ, S, dl l (-m), R, hl, g3, ?_, fun x hx => ?_, key, ?_⟩
  · rw [a3, ← hB _ hl, e0]
  · show c.l.chart (exchange x) = _
    rw [a2 (exch_closure hx)]
    have h5 := (lens_point hv hcp (exch_closure hx)).1
    conv_lhs => rw [← e0]
    show dk m ((dl l (-m)).chart (exchange x)) = _
    rw [← h5]; exact N36_2Fin.dk_pk m _
  · refine zero_comp (Y := (prj S).X '' Iic (φ (dl l (-m)) c.stop)) (A := (c.raw.map expPacked).trace) (fun w => ?_) ?_ (Run'.zero_off _) g4
    all_goals rw [N53_2Fin.trace_map_on (exp_cont (key ▸ insert_subset_insert (image_subset_range _ _))), key]
    · constructor
      · rintro ⟨x, rfl | ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, e⟩
        · rw [N42_4Fin.expPacked_one] at e; exact absurd e (OnePoint.infty_ne_coe _)
        · rw [N29_5Fin.packed_eq, N34_5FinPrj.expPacked_pk, N29_5Fin.exp_deck] at e
          exact ⟨t, ht, OnePoint.coe_injective e⟩
      · rintro ⟨t, ht, rfl⟩
        refine ⟨_, .inr ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [N29_5Fin.packed_eq, N34_5FinPrj.expPacked_pk, N29_5Fin.exp_deck]; rfl
    · exact ⟨_, .inl rfl, N42_4Fin.expPacked_one⟩

end IGBlueprint.Lib.N53_4Fin
