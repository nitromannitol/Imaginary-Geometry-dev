import IGBlueprint.Lib.N6_4FinWin
import IGBlueprint.Lib.N4_6IndexedCover
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N14_1LocalField
import IGBlueprint.Lib.N14_1CommonObservation
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.CurveBorel

/-!
# Node 6.4: one coupling for all launches in a lens

* `launch_valid`: an inclusion is a valid launch of every nest over the interval before its gap;
* **`exists_couple`**: the chord of `wa` and the chord of `wb`, with their fields, have a coupling in
  which the two launches through one lens have the same segment in every flared nest, and the
  marginals are exact and absolutely continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped Classical Real

namespace IGBlueprint.Lib.N6_4Fin

open IGBlueprint IGBlueprint.Lib.N4_6ReceiverIndex

/-- The launch clause of node 4.1 at the variance `q`. -/
def LaunchClause (q : ℝ) : Prop :=
  ∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
    Equivalent (A.experiment N q) (B.experiment N q) ∧
    ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G

/-- The segment of a curve read in a nest. -/
def seg (N : Nest) (G : SphereMap) (c : Curve) : Curve :=
  (c.through (G '' N.inner.edge.trace)).map (InverseOn G (closure (onSphere N.outer.inside)))

variable {G F : SphereMap} {a b a₀ b₀ s j β k : ℝ} {l : Marks}

theorem outer_half {N : Nest} (hN : N.valid) : onSphere N.outer.inside ⊆ half := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, N4_1.inside_le_hWin hN.2.2.1 hz, rfl⟩

theorem launch_valid (I : Incl G a b) {N : Nest} (hN : N.valid) (hf : N.outer.flat ⊆ Iio a)
    {w : Word} (hw : w.ready) {A : ℂ → ℝ} (hA : Lift H (localCoord G) A) :
    (⟨w, G, A⟩ : Launch).valid N := by
  have hs := outer_half hN
  have hs' : points N.outer.inside ⊆ H := N4_1.inside_le_hWin hN.2.2.1
  have hcl := closure_mono hs
  have hr : ∀ x ∈ N.outer.flat, x ∉ Icc a b := fun x hx h => absurd h.1 (not_le.2 (hf hx))
  refine ⟨hw, I.zero, I.cont.mono hcl, I.inj.mono hcl, I.maps.mono_left hs, ?_, I.diff.mono hs',
    ⟨hA.1.mono hs', fun z hz => hA.2 z (hs' hz)⟩, (rl_mono I).mono hf, fun x hx => rl_spec I (hr x hx)⟩
  rintro ⟨x, hx, h⟩
  have h1 : x = pole := I.inj (hcl hx) pole_mem (h.trans I.top.symm)
  exact hN.2.2.1.2.2.2.2.2.2.2 (h1 ▸ hx)

theorem mark_iff (I : Incl F a b) (hl : LeftList l) {y : ℝ} (hy : y < a) :
    y ∈ (wa l β a b).marks ↔ rl F y ∈ (wb F l β).marks := by
  have hyi : y ∉ Icc a b := fun h => absurd h.1 (not_le.2 hy)
  constructor
  · intro h
    rcases mem_marks.1 h with h | ⟨p, hp, h⟩ | ⟨p, hp, h⟩
    · exact mem_marks.2 (Or.inl (by rw [h, rl_zero I]))
    · exact mem_marks.2 (Or.inr (Or.inl ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, by rw [h]⟩))
    · have hp' : p ∈ [((0 : ℝ), β), (a, -β), (b, β)] := hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl
      · exact mem_marks.2 (Or.inl (by rw [← h, rl_zero I]))
      · exact absurd h hy.ne'
      · exact absurd h (hy.trans I.ab).ne'
  · intro h
    by_contra hn
    exact (heights_wb (k := 1) I hl hyi hn).1 h

theorem lift_comp {f g : ℂ → ℂ} {A B : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g H) (hm : MapsTo g H U)
    (hA : Lift U f A) (hB : Lift H g B) : Lift H (f ∘ g) fun z => A (g z) + B z :=
  N14_1.lift_comp_on QuantumZipper.isOpen_H hU hf hg hm hA hB

theorem lift_congr {f g : ℂ → ℂ} {A : ℂ → ℝ} (hA : Lift H f A) (h : EqOn g f H) : Lift H g A :=
  ⟨hA.1, fun z hz => by rw [h.deriv QuantumZipper.isOpen_H hz]; exact hA.2 z hz⟩

/-- **Reading a field through a window.** -/
theorem coord_through {W V : Window} {f g : ℂ → ℂ} {A B : ℂ → ℝ} {G : SphereMap}
    (hW : points W ⊆ H) (hf : DifferentiableOn ℂ f H) (hfi : InjOn f H) (hfm : MapsTo f H H)
    (hA : ContinuousOn A H) (hg : DifferentiableOn ℂ g H) (hgi : InjOn g H)
    (hgm : MapsTo g H (points W)) (hB : ContinuousOn B H) (hV : points V ⊆ H)
    (hG : EqOn (localCoord G) (f ∘ g) H) (χ : ℝ) (h : HField) :
    coordField V (localCoord G) (fun z => A (g z) + B z) χ h =
      coordField V g B χ (coordField W f A χ h) := by
  have h1 := N4_6FieldCompose.pullAdd_comp (U := hWin) (a := fun z => -χ * A z)
    (b := fun z => -χ * B z) (hf.mono hW) (hfi.mono hW) (fun z hz => hfm (hW hz))
    (continuousOn_const.mul (hA.mono hW)) (hg.mono hV) (hgi.mono hV) (hgm.mono_left hV)
    (continuousOn_const.mul (hB.mono hV)) h
  refine Eq.trans ?_ h1.symm
  exact N14_1.pullAdd_congrOn (fun z hz => hG (hV hz)) (fun z _ => by simp only; ring) h

theorem middle_half {N : Nest} (hN : N.valid) : points N.middle.inside ⊆ H :=
  N4_1.inside_le_hWin hN.2.1

theorem outer_nhds {N : Nest} (hN : N.valid) (x : ℝ) :
    𝓝[points N.outer.inside] (x : ℂ) ≤ 𝓝[H] (x : ℂ) :=
  nhdsWithin_mono _ (N4_1.inside_le_hWin hN.2.2.1)

/-- **One coupling for all launches.** -/
theorem exists_couple (hL : LaunchClause k) (hC : CorrClause k) (hk : 0 < k) (I : Incl F a b)
    (hl : LeftList l) (hβ : -2 < β) (hcum : ∀ r, 0 ≤ r → -2 < cl l r)
    (ha₀ : 0 < a₀) (ha : a₀ < a) (hb : b < b₀) (hs : 0 < s) (hs1 : s < 1) :
    ∃ J : Measure ((Curve × HField) × (Curve × HField)), IsProbabilityMeasure J ∧
      J.map Prod.fst = paired k (wa l β a b) ∧ J.map Prod.snd ≪ paired k (wb F l β) ∧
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
  have hla := legal_wa hl I.apos I.ab hβ hcum
  have hlb := legal_wb I hl hβ hcum
  set wA := wa l β a b with hwA
  set wB := wb F l β with hwB
  set W := lensWin a₀ b₀ s j with hWdef
  have hW : Obs W j a b := obs_lens ha₀ ha hb hs hs1 hj
  have hWp : points W = kap L j '' H := points_win (kap_open IL hj0)
  have hgm : MapsTo (kap L j) H (points W) := fun z hz => by rw [hWp]; exact ⟨z, hz, rfl⟩
  obtain ⟨AK, hAK, hAK0⟩ := kap_lift IL hgap
  have eA := emb_id hj0 hj
  obtain ⟨AB, eB, -⟩ := emb_incl I hj hj'
  -- the field comparison on the window
  have c1 := corr_of (β := β) hC hk I.apos I.ab hj hl hW (w := wA) eA fun x _ hx => ⟨hx, rfl⟩
  have c2 := corr_of (β := β) hC hk I.apos I.ab hj hl hW (w := wB) eB fun x hxi hx =>
    heights_wb I hl hxi hx
  have hobs := c1.1.trans c2.2
  -- the coupling
  have hPA : IsProbabilityMeasure (paired k wA) := N4_1.isProbabilityMeasure_paired hk hla.1
  have hPB : IsProbabilityMeasure (paired k wB) := N4_1.isProbabilityMeasure_paired hk hlb.1
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hmeas : ∀ {f : ℂ → ℂ} {A : ℂ → ℝ} {g : ℝ → ℝ}, Emb f A g j a b →
      Measurable (coordField W f A (chi k) : HField → Fld W) := fun {f A g} e =>
    N4_1.measurable_pullAdd (e.diff.mono hW.sub) (e.inj.mono hW.sub)
      (fun z hz => e.maps (hW.sub hz)) (fun z hz => (e.lift.2 z (hW.sub hz)).1)
      (continuousOn_const.mul (e.lift.1.mono hW.sub))
  obtain ⟨J, hJP, hJ1, hJ2, hJe⟩ := N14_1.exists_common_observation (paired k wA) (paired k wB)
    (fun p => coordField W (mc (-j) (j ^ 2) j) (argDn j) (chi k) p.2)
    ((hmeas eA).comp measurable_snd)
    (fun p => coordField W (fun u => localCoord F (mc (-j) (j ^ 2) j u)) AB (chi k) p.2)
    ((hmeas eB).comp measurable_snd) (by
      have e1 := Measure.map_map (hmeas eA) (measurable_snd (α := Curve) (β := HField))
        (μ := paired k wA)
      have e2 := Measure.map_map (hmeas eB) (measurable_snd (α := Curve) (β := HField))
        (μ := paired k wB)
      rw [N4_1.paired_snd' hk hla.1] at e1
      rw [N4_1.paired_snd' hk hlb.1] at e2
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
  let LA : Launch := ⟨wA, L, fun z => argDn j (kap L j z) + AK z⟩
  let LB : Launch := ⟨wB, F ∘ L, fun z => AB (kap L j z) + AK z⟩
  have hLA : LA.valid (nest i) := launch_valid IL hN hflat (N5_2.ready_of_legal hla) liftA
  have hLB : LB.valid (nest i) := launch_valid IF hN hflat (N5_2.ready_of_legal hlb) liftB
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
    refine ⟨mark_iff I hl hy, ⟨0, ?_, ?_⟩, fun h => (heights_wb I hl hyi h).2.symm⟩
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

end IGBlueprint.Lib.N6_4Fin
