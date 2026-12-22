import IGBlueprint.Lib.N4_6ReceivingCode
import IGBlueprint.Lib.N28_2P1

/-!
# Node 28.2, piece P2c: a launch which is read from its values inside the outer cap

`exists_launch_code`: as `N4_6ReceivingCode.exists_receiving_code`, but the candidate chart has to agree with the
launch only at the points of the outer cap; no limits from the rest of the half-plane are needed.
`measurableSet_wrong`: the set of the parameters and samples which are not read correctly.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical

namespace IGBlueprint.Lib.N28_2P2c

open IGBlueprint IGBlueprint.Lib.N4_6CompactInverse IGBlueprint.Lib.N4_6ChartCode
open IGBlueprint.Lib.N4_6SegmentCode IGBlueprint.Lib.N4_6FieldCode IGBlueprint.Lib.N4_6FieldRead
open IGBlueprint.Lib.N4_1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- The continuous chart on the closed cap is read from the values in the cap. -/
theorem exists_closed_code {Ω : Type*} [MeasurableSpace Ω] {U : Window} (a : closure (onSphere U)) {F : Ω → ℂ → ℂ}
    (hF : Measurable fun p : Ω × ℂ => F p.1 p.2) :
    ∃ G : Ω → C(closure (onSphere U), Sph), Measurable G ∧
      ∀ ω (A : SphereMap), ContinuousOn A (closure (onSphere U)) → (∀ w ∈ points U, pt (F ω w) = A (pt w)) →
        ∀ z : closure (onSphere U), G ω z = A z := by
  let K := closure (onSphere U)
  have hK : IsCompact K := isClosed_closure.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : Nonempty K := ⟨a⟩
  have hp : ∀ z : K, ∃ w : ℕ → ℂ, (∀ n, w n ∈ points U) ∧ Tendsto (fun n => pt (w n)) atTop (𝓝 (z : Sph)) := fun z => by
    obtain ⟨x, hx, hxz⟩ := mem_closure_iff_seq_limit.1 z.2
    choose w hw hwx using hx
    exact ⟨w, hw, hxz.congr fun n => (hwx n).symm⟩
  choose w hw hwz using hp
  let B (ω : Ω) (z : K) := limUnder atTop fun n => pt (F ω (w z n))
  have hBm (z : K) : Measurable fun ω => B ω z :=
    (StronglyMeasurable.limUnder fun n =>
      (PathMeasurable.measurable_pt.comp (hF.comp (measurable_id.prodMk measurable_const))).stronglyMeasurable).measurable
  obtain ⟨G, hG, hGe⟩ := exists_continuous_code (X := K) (Y := Sph) hBm
  refine ⟨G, hG, fun ω A hA hAF z => ?_⟩
  have hB (z : K) : B ω z = A z := by
    refine Tendsto.limUnder_eq ?_
    refine ((hA z z.2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hwz z, Eventually.of_forall fun n =>
      subset_closure ⟨_, hw z n, rfl⟩⟩)).congr fun n => ?_
    exact (hAF _ (hw z n)).symm
  have hBc : Continuous (B ω) := (hA.comp_continuous continuous_subtype_val fun w => w.2).congr fun z => (hB z).symm
  exact (hGe ω hBc z).trans (hB z)

/-- **The two observations of a launch**, read from its values in the outer cap. -/
theorem exists_launch_code {Ω : Type*} [MeasurableSpace Ω] {N : Nest} (hN : N.valid) (k : ℝ)
    {F : Ω → ℂ → ℂ} {arg : Ω → ℂ → ℝ} (hF : Measurable fun p : Ω × ℂ => F p.1 p.2)
    (harg : Measurable fun p : Ω × ℂ => arg p.1 p.2) :
    ∃ S : Ω × Curve → Curve, ∃ E : Ω × HField → Fld N.middle.inside, Measurable S ∧ Measurable E ∧
      ∀ ω (L : Launch), L.valid N → EqOn (F ω) (localCoord L.embed) (points N.outer.inside) →
        EqOn (arg ω) L.arg (points N.middle.inside) →
        (∀ c, c.start = pt 0 → c.trace ⊆ closure half → S (ω, c) = L.segment N c) ∧
        (∀ h, E (ω, h) = L.localField N k h) := by
  let K := closure (onSphere N.outer.inside)
  have hK : IsCompact K := isClosed_closure.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have h0 : pt 0 ∈ K := realPt_mem_closure hN.2.2.1 ⟨hN.2.2.1.1.le, hN.2.2.1.2.1.le⟩
  let a : K := ⟨pt 0, h0⟩
  have : Nonempty K := ⟨a⟩
  obtain ⟨C, hCm, hCe⟩ := exists_closed_code (U := N.outer.inside) a hF
  obtain ⟨S₀, hS₀m, hS₀e⟩ := exists_segment_code hN
  let S (p : Ω × Curve) := S₀ (C p.1, p.2)
  have hSm : Measurable S := hS₀m.comp ((hCm.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨G, hGm, hGe⟩ := exists_measurable_compact_inverse (X := K) (Y := Sph)
  let Q (ω : Ω) (z : ℂ) := value (G (C ω, pt z))
  have hQm : Measurable fun p : Ω × ℂ => Q p.1 p.2 :=
    IGBlueprint.Lib.N1_1.measurable_value.comp (measurable_subtype_coe.comp
      (hGm.comp ((hCm.comp measurable_fst).prodMk (PathMeasurable.measurable_pt.comp measurable_snd))))
  let D (ω : Ω) : Set ℂ := {z | Q ω z ∈ points N.middle.inside ∧ F ω (Q ω z) = z}
  have hD (z : ℂ) : MeasurableSet {ω | z ∈ D ω} := by
    have hQ : Measurable fun ω => Q ω z := hQm.comp (measurable_id.prodMk measurable_const)
    exact (hQ N.middle.inside.isOpen.measurableSet).inter
      (measurableSet_eq_fun (hF.comp (measurable_id.prodMk hQ)) measurable_const)
  obtain ⟨E, hEm, hEe⟩ := exists_pullAdd_version (U := hWin) (V := N.middle.inside)
    (F := F) (G := Q) (D := D) (b := fun ω z => -chi k * arg ω z)
    hD (fun z => hQm.comp (measurable_id.prodMk measurable_const)) (harg.const_mul _)
  refine ⟨S, E, hSm, hEm, ?_⟩
  intro ω L hL hF₀ harg'
  have hsub := middle_subset_outer hN
  have hF' := hF₀.mono hsub
  have hC (z : K) : C ω z = L.embed z := hCe ω L.embed hL.2.2.1 (fun w hw => by
    rw [hF₀ hw]; exact (embed_pt hL hw).1.symm) z
  have hCi : Function.Injective (C ω) := by
    intro x y he
    apply Subtype.ext
    rw [hC, hC] at he
    exact hL.2.2.2.1 x.2 y.2 he
  have hQ (z : ℂ) (hz : z ∈ points N.middle.inside) : Q ω (F ω z) = z := by
    have hzK : pt z ∈ K := subset_closure ⟨_, hsub hz, rfl⟩
    have hpt := (embed_pt hL (hsub hz)).1
    have hval : C ω ⟨pt z, hzK⟩ = pt (F ω z) := by rw [hC, hF' hz]; exact hpt
    unfold Q
    rw [← hval, hGe (C ω) hCi]
    rfl
  have hd : D ω = F ω '' points N.middle.inside := by
    ext z
    constructor
    · intro hz
      exact ⟨Q ω z, hz.1, hz.2⟩
    · rintro ⟨w, hw, rfl⟩
      change Q ω (F ω w) ∈ points N.middle.inside ∧ F ω (Q ω (F ω w)) = F ω w
      rw [hQ w hw]
      exact ⟨hw, rfl⟩
  have hFd : DifferentiableOn ℂ (F ω) (points N.middle.inside) :=
    (hL.2.2.2.2.2.2.1.mono hsub).congr hF'
  have hFi : InjOn (F ω) (points N.middle.inside) := ((injOn_localCoord hL).mono hsub).congr hF'.symm
  have hFm : MapsTo (F ω) (points N.middle.inside) (points hWin) := by
    intro z hz
    rw [hF' hz]
    exact (embed_pt hL (hsub hz)).2
  have hb : ContinuousOn (fun z => -chi k * arg ω z) (points N.middle.inside) :=
    ((hL.2.2.2.2.2.2.2.1.1.mono hsub).congr harg').const_mul _
  refine ⟨fun c hc ht => hS₀e (C ω) L hL hC c hc ht, fun h => ?_⟩
  rw [hEe ω hFd hFi hFm hb hQ hd h]
  exact pullAdd_congr_on h hF' (fun z hz => by rw [harg' hz])

open IGBlueprint.Lib.N28_2FinPer in
/-- **The samples which are read wrongly.** -/
theorem measurableSet_wrong {Ω : Type*} [MeasurableSpace Ω] {k m : ℝ} (hk : flowing k) (hm : -2 < m) (s : Side)
    {N : Nest} (hN : N.valid) {S : Ω × Curve → Curve} {E : Ω × HField → Fld N.middle.inside} (hS : Measurable S)
    (hE : Measurable E) :
    MeasurableSet {q : Ω × (Curve × HField) | ¬ (landG k m s N (E (q.1, q.2.2)) = S (q.1, q.2.1) ∧
      ∀ i : Side, BankVal N i (E (q.1, q.2.2)) ((Word.one s 0 m).heights k i.sign))} := by
  have hE' : Measurable fun q : Ω × (Curve × HField) => E (q.1, q.2.2) := by fun_prop
  have hS' : Measurable fun q : Ω × (Curve × HField) => S (q.1, q.2.1) := by fun_prop
  refine MeasurableSet.compl (s := {q : Ω × (Curve × HField) | landG k m s N (E (q.1, q.2.2)) = S (q.1, q.2.1) ∧
    ∀ i : Side, BankVal N i (E (q.1, q.2.2)) ((Word.one s 0 m).heights k i.sign)}) ?_
  have : Finite Side := Finite.of_injective (fun e : Side => decide (e = .left)) fun a b h => by
    cases a <;> cases b <;> simp_all
  have h1 := MeasurableSet.iInter fun i : Side =>
    (N28_2P1.measurableSet_bankVal (N := N) i ((Word.one s 0 m).heights k i.sign)).preimage hE'
  have h2 : {q : Ω × (Curve × HField) | ∀ i : Side, BankVal N i (E (q.1, q.2.2)) ((Word.one s 0 m).heights k i.sign)} =
      ⋂ i : Side, (fun q : Ω × (Curve × HField) => E (q.1, q.2.2)) ⁻¹'
        {η | BankVal N i η ((Word.one s 0 m).heights k i.sign)} := by
    ext q; simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
  have h3 : MeasurableSet {q : Ω × (Curve × HField) |
      ∀ i : Side, BankVal N i (E (q.1, q.2.2)) ((Word.one s 0 m).heights k i.sign)} := by rw [h2]; exact h1
  exact (measurableSet_eq_fun ((N28_2P1.landG_spec hk hm s hN).1.comp hE') hS').inter h3

end IGBlueprint.Lib.N28_2P2c
