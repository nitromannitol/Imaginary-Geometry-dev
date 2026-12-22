import IGBlueprint.Lib.N13_2FinCor
import IGBlueprint.Lib.N6_4FinCouple

/-!
# Node 13.2: one coupling for all launches, for general words

`couple_gen`: the chords of two words whose heights correspond under an inclusion `F` are coupled in
such a way that their segments in every flared nest of a lens agree, when the second chord is read
through `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N13_2Fin

open IGBlueprint IGBlueprint.Lib.N6_4Fin IGBlueprint.Lib.N4_6ReceiverIndex

variable {a b k a₀ b₀ s : ℝ} {F : SphereMap}

/-- The heights of `v` are those of `w` read through the inclusion, off the missing interval. -/
def Same (k : ℝ) (F : SphereMap) (a b : ℝ) (w v : Word) : Prop :=
  ∀ x : ℝ, x ∉ Icc a b → (x ∈ w.marks ↔ rl F x ∈ v.marks) ∧
    (x ∉ w.marks → v.heights k (rl F x) = w.heights k x)

/-- **One coupling for all launches.** -/
theorem couple_gen (hL : LaunchClause k) (hC : CorrClause k) (hk : 0 < k) (I : Incl F a b)
    {w v : Word} (hw : w.ready) (hv : v.ready) (hwv : Same k F a b w v)
    (ha₀ : 0 < a₀) (ha : a₀ < a) (hb : b < b₀) (hs : 0 < s) (hs1 : s < 1) :
    ∃ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J ∧
      J.map Prod.fst = paired k w ∧ J.map Prod.snd ≪ paired k v ∧
      ∀ᵐ p ∂J, ∀ i : FlaredIndex, (nest i).outer.flat ⊆ Iio a₀ →
        seg (nest i) (lens a₀ b₀ s) p.1.1 = seg (nest i) (F ∘ lens a₀ b₀ s) p.2.1 := by
  obtain ⟨j, hj⟩ : (Ioo a b).Nonempty := nonempty_Ioo.2 I.ab
  obtain ⟨j', hj'⟩ := I.gap
  have hj0 : 0 < j := I.apos.trans hj.1
  have hj₀ : j ∈ Ioo a₀ b₀ := ⟨ha.trans hj.1, hj.2.trans hb⟩
  have h₀ : a₀ < b₀ := hj₀.1.trans hj₀.2
  set L := lens a₀ b₀ s with hLdef
  have IL : Incl L a₀ (lensQ a₀ b₀ s) := lens_incl ha₀ h₀ hs hs1
  have hgap : realPt j ∉ L '' closure half := lens_gap h₀ hs hs1 ha₀ hj₀
  have IF : Incl (F ∘ L) a₀ (lensQ a₀ b₀ s) := I.comp IL fun x hx => by
    obtain ⟨y, hy, he⟩ := lens_real ha₀ h₀ hs hx
    exact ⟨y, fun h => hy ⟨ha.le.trans h.1, h.2.trans hb.le⟩, he⟩
  set W := lensWin a₀ b₀ s j with hWdef
  have hW : Obs W j a b := obs_lens ha₀ ha hb hs hs1 hj
  have hWp : points W = kap L j '' H := points_win (kap_open IL hj0)
  have hgm : MapsTo (kap L j) H (points W) := fun z hz => by rw [hWp]; exact ⟨z, hz, rfl⟩
  obtain ⟨AK, hAK, hAK0⟩ := kap_lift IL hgap
  have eA := emb_id hj0 hj
  obtain ⟨AB, eB, -⟩ := emb_incl I hj hj'
  -- the field comparison on the window
  obtain ⟨u, hu, S, hS, huh⟩ := exists_common_word (a := a) (b := b) hk hj0 w
  have c1 := corr_gen hC hj0 hj hW (w := w) (w₀ := w) hu hS huh eA fun x _ hx => ⟨hx, rfl⟩
  have c2 := corr_gen hC hj0 hj hW (w := v) (w₀ := w) hu hS huh eB fun x hxi hx =>
    ⟨fun h => hx ((hwv x hxi).1.2 h), (hwv x hxi).2 hx⟩
  have hobs := c1.1.trans c2.2
  -- the coupling
  have hPA : IsProbabilityMeasure (paired k w) := N4_1.isProbabilityMeasure_paired hk hw.1
  have hPB : IsProbabilityMeasure (paired k v) := N4_1.isProbabilityMeasure_paired hk hv.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hmeas : ∀ {f : ℂ → ℂ} {A : ℂ → ℝ} {g : ℝ → ℝ}, Emb f A g j a b →
      Measurable (coordField W f A (chi k) : HField → Fld W) := fun {f A g} e =>
    N4_1.measurable_pullAdd (e.diff.mono hW.sub) (e.inj.mono hW.sub)
      (fun z hz => e.maps (hW.sub hz)) (fun z hz => (e.lift.2 z (hW.sub hz)).1)
      (continuousOn_const.mul (e.lift.1.mono hW.sub))
  obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := N14_1.exists_common_observation (paired k w) (paired k v)
    (fun p => coordField W (mc (-j) (j ^ 2) j) (argDn j) (chi k) p.2)
    ((hmeas eA).comp measurable_snd)
    (fun p => coordField W (fun u => localCoord F (mc (-j) (j ^ 2) j u)) AB (chi k) p.2)
    ((hmeas eB).comp measurable_snd) (by
      have e1 := Measure.map_map (hmeas eA) (measurable_snd (α := Curve) (β := HField))
        (μ := paired k w)
      have e2 := Measure.map_map (hmeas eB) (measurable_snd (α := Curve) (β := HField))
        (μ := paired k v)
      rw [N4_1.paired_snd' hk hw.1] at e1
      rw [N4_1.paired_snd' hk hv.1] at e2
      rw [show (fun p : Curve × HField => coordField W (mc (-j) (j ^ 2) j) (argDn j) (chi k) p.2) =
        coordField W (mc (-j) (j ^ 2) j) (argDn j) (chi k) ∘ Prod.snd from rfl, ← e1,
        show (fun p : Curve × HField => coordField W (fun u => localCoord F (mc (-j) (j ^ 2) j u))
          AB (chi k) p.2) = coordField W (fun u => localCoord F (mc (-j) (j ^ 2) j u)) AB (chi k) ∘
            Prod.snd from rfl, ← e2]
      exact hobs)
  refine ⟨J, hJP, hJ1, hJ2, ?_⟩
  rw [ae_all_iff]
  intro i
  by_cases hflat : (nest i).outer.flat ⊆ Iio a₀
  swap
  · exact ae_of_all _ fun _ h => absurd h hflat
  have hN := nest_valid i
  -- the two launches
  have eqA : EqOn (localCoord L) (mc (-j) (j ^ 2) j ∘ kap L j) H := fun z hz =>
    (dn_kap IL hj0 hz).symm
  have eqB : EqOn (localCoord (F ∘ L))
      ((fun u => localCoord F (mc (-j) (j ^ 2) j u)) ∘ kap L j) H := fun z hz => by
    show value (F (L (pt z))) = value (F (pt (mc (-j) (j ^ 2) j (kap L j z))))
    rw [dn_kap IL hj0 hz, coord_pt IL hz]
  have hkm := kap_maps IL hj0
  have liftA : Lift H (localCoord L) fun z => argDn j (kap L j z) + AK z :=
    lift_congr (lift_comp QuantumZipper.isOpen_H eA.diff (kap_diff IL) hkm eA.lift hAK) eqA
  have liftB : Lift H (localCoord (F ∘ L)) fun z => AB (kap L j z) + AK z :=
    lift_congr (lift_comp QuantumZipper.isOpen_H eB.diff (kap_diff IL) hkm eB.lift hAK) eqB
  let LA : Launch := ⟨w, L, fun z => argDn j (kap L j z) + AK z⟩
  let LB : Launch := ⟨v, F ∘ L, fun z => AB (kap L j z) + AK z⟩
  have hLA : LA.valid (nest i) := launch_valid IL hN hflat hw liftA
  have hLB : LB.valid (nest i) := launch_valid IF hN hflat hv liftB
  have hmatch : LA.matchesOn (nest i) k LB := by
    intro x hx
    have hxa : x < a₀ := hflat (Ioo_subset_Icc_self hx)
    have hxi : x ∉ Icc a₀ (lensQ a₀ b₀ s) := fun h => absurd h.1 (not_le.2 hxa)
    have hy : rl L x < a := by
      by_contra h
      have hno : ∀ y ∈ Ioo a₀ b₀, rl L x < y := fun y hy =>
        rl_lt IL (lens_gap h₀ hs hs1 ha₀ hy) hxa
      have := hno a ⟨ha, I.ab.trans hb⟩
      exact h this
    have hyi : rl L x ∉ Icc a b := fun h => absurd h.1 (not_le.2 hy)
    have hwA' : LA.wall x = rl L x := rfl
    have hwB' : LB.wall x = rl F (rl L x) := by
      show (value (F (L (realPt x)))).re = _
      rw [rl_spec IL hxi]
      rfl
    rw [hwA', hwB']
    refine ⟨(hwv _ hyi).1, ⟨0, ?_, ?_⟩, fun h => ((hwv _ hyi).2 h).symm⟩
    · refine Tendsto.mono_left ?_ (outer_nhds hN x)
      have h1 := (eA.near _ (by
        have := (up_real_lt hj0 hj.1 hy).2
        exact ⟨(lo_lt hj0 hj.2).trans this.1, this.2⟩) (up_real_lt hj0 hj.1 hy).2.1).comp
          (show Tendsto (kap L j) (𝓝[H] (x : ℂ)) (𝓝[H] ((hi j (rl L x) : ℝ) : ℂ)) from ?_)
      · simpa using h1.add (hAK0 x hxa)
      · refine tendsto_nhdsWithin_iff.2 ⟨coord_value (Φ := fun x => up j (L x)) (f := kap L j)
          ((continuous_mb (pow_ne_zero 2 hj0.ne')).comp_continuousOn IL.cont)
          (fun z hz => (kap_pt IL hz).symm) ?_, ?_⟩
        · show up j (L (realPt x)) = _
          rw [rl_spec IL hxi]
          exact (up_real_lt hj0 hj.1 hy).1
        · filter_upwards [self_mem_nhdsWithin] with z hz using hkm hz
    · refine Tendsto.mono_left ?_ (outer_nhds hN x)
      have h1 := (eB.near _ (by
        have := (up_real_lt hj0 hj.1 hy).2
        exact ⟨(lo_lt hj0 hj.2).trans this.1, this.2⟩) (up_real_lt hj0 hj.1 hy).2.1).comp
          (show Tendsto (kap L j) (𝓝[H] (x : ℂ)) (𝓝[H] ((hi j (rl L x) : ℝ) : ℂ)) from ?_)
      · simpa using h1.add (hAK0 x hxa)
      · refine tendsto_nhdsWithin_iff.2 ⟨coord_value (Φ := fun x => up j (L x)) (f := kap L j)
          ((continuous_mb (pow_ne_zero 2 hj0.ne')).comp_continuousOn IL.cont)
          (fun z hz => (kap_pt IL hz).symm) ?_, ?_⟩
        · show up j (L (realPt x)) = _
          rw [rl_spec IL hxi]
          exact (up_real_lt hj0 hj.1 hy).1
        · filter_upwards [self_mem_nhdsWithin] with z hz using hkm hz
  obtain ⟨-, G, hGm, hG1, hG2⟩ := hL (nest i) LA LB hN hLA hLB hmatch
  have t1 : ∀ᵐ p ∂J, G (LA.localField (nest i) k p.1.2) = LA.segment (nest i) p.1.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hJ1]; exact hG1.1)
  have t2 : ∀ᵐ p ∂J, G (LB.localField (nest i) k p.2.2) = LB.segment (nest i) p.2.1 :=
    ae_of_ae_map measurable_snd.aemeasurable (hJ2.ae_le hG2.1)
  filter_upwards [t1, t2, hJe] with p h1 h2 h3 _
  show LA.segment (nest i) p.1.1 = LB.segment (nest i) p.2.1
  rw [← h1, ← h2]
  congr 1
  have m1 := coord_through (V := (nest i).middle.inside) (G := L) hW.sub eA.diff eA.inj eA.maps
    eA.lift.1 (kap_diff IL) (kap_inj IL hj0) hgm hAK.1 (middle_half hN) eqA (chi k) p.1.2
  have m2 := coord_through (V := (nest i).middle.inside) (G := F ∘ L) hW.sub eB.diff eB.inj eB.maps
    eB.lift.1 (kap_diff IL) (kap_inj IL hj0) hgm hAK.1 (middle_half hN) eqB (chi k) p.2.2
  exact m1.trans ((congrArg _ h3).trans m2.symm)

end IGBlueprint.Lib.N13_2Fin
