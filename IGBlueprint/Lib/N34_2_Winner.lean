import IGBlueprint.Lib.N34_2_Eval
import IGBlueprint.Lib.N34_2_Tail
import IGBlueprint.Lib.N34_2_LevelRead

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N34_2

variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

/-- 34.2/11. -/
theorem Winner (P : Measure Ω) (d : InwardSurvey p Ω Y) (hd : d.valid P) (j : ℕ) (t : ℝ≥0) (n i : ℕ) (hi : i ≤ n) :
    let E := {x | x ∈ d.active j ∧ x ∈ d.active i ∧ d.s j x + t < d.s i x ∧
        ∀ l ≤ n, x ∈ d.active l → d.s j x + t < d.s l x →
          d.time i x < d.time l x ∨ (d.time i x = d.time l x ∧ i ≤ l)}
    Known (d.law P i) (observed (d.Z i)) E ∧
      Recovers (P.restrict E) (d.Z i) (fun x =>
        (d.Z j x,(d.tail j x).past t,d.turn i x - d.turn j x,d.s j x,d.s i x)) := by
  intro E
  have hdi := (hd.2.2 i).2
  obtain ⟨hZ, _, _, ⟨_, Rr, hRr, hRrae⟩, hearl, _⟩ := hdi
  have hlev := fun l => (LevelRead P d hd l).2
  choose R hR hRae using hlev
  have hearl' := fun l => (hearl l).2
  choose g hg hgae using hearl'
  set u : ℝ × Y × CircleWord → ℝ := fun z => (g j z).elim 0 (fun a => R j a.1) with hu
  set v : ℕ → ℝ × Y × CircleWord → ℝ := fun l z => (g l z).elim 0 (fun b => R l b.1) with hv
  set w : ℕ → ℝ × Y × CircleWord → ℝ := fun l z => (g l z).elim 0 (fun b => b.1.1) with hw
  have hum : Measurable u := (measurable_option_elim ((hR j).comp measurable_fst) 0).comp (hg j)
  have hvm : ∀ l, Measurable (v l) :=
    fun l => (measurable_option_elim ((hR l).comp measurable_fst) 0).comp (hg l)
  have hwm : ∀ l, Measurable (w l) :=
    fun l => (measurable_option_elim (measurable_fst.comp measurable_fst) 0).comp (hg l)
  have hnm : ∀ l, Measurable (fun z => g l z ≠ none) :=
    fun l => measurableSet_setOf.1 (hg l (measurableSet_option_ne_none _))
  set B : Set (ℝ × Y × CircleWord) := {z | g j z ≠ none ∧ u z + t < R i z ∧
    ∀ l, l ≤ n → g l z ≠ none → u z + t < v l z →
      z.1 < w l z ∨ (z.1 = w l z ∧ i ≤ l)} with hB
  have hBm : MeasurableSet B := by
    refine measurableSet_setOf.2 ((hnm j).and ?_)
    have hlt : Measurable (fun z => u z + t < R i z) :=
      measurableSet_setOf.1 (measurableSet_lt (hum.add_const _) (hR i))
    refine hlt.and (Measurable.forall fun l => measurable_const.imp ((hnm l).imp ?_))
    have h1 : Measurable (fun z => u z + t < v l z) :=
      measurableSet_setOf.1 (measurableSet_lt (hum.add_const _) (hvm l))
    have h2 : Measurable (fun z : ℝ × Y × CircleWord => z.1 < w l z) :=
      measurableSet_setOf.1 (measurableSet_lt measurable_fst (hwm l))
    have h3 : Measurable (fun z : ℝ × Y × CircleWord => z.1 = w l z) :=
      measurableSet_setOf.1 (measurableSet_eq_fun measurable_fst (hwm l))
    exact h1.imp (h2.or (h3.and measurable_const))
  have htr : ∀ l, ∀ᵐ x ∂P, x ∈ d.active l → R l (d.Z l x) = d.s l x :=
    fun l => (ae_restrict_iff'₀ (hd.2.2 l).1).1 (hRae l)
  have hact : ∀ᵐ x ∂d.law P i, x ∈ d.active i := ae_restrict_mem₀ (hd.2.2 i).1
  have hgood : ∀ᵐ x ∂d.law P i, x ∈ d.active i ∧ (d.e x).chain ∧
      (∀ l, g l (d.Z i x) = d.earlier i l x) ∧ (∀ l, x ∈ d.active l → R l (d.Z l x) = d.s l x) := by
    filter_upwards [hact, ae_restrict_of_ae (s := d.active i) hd.2.1,
      ae_all_iff.2 hgae, ae_restrict_of_ae (s := d.active i) (ae_all_iff.2 htr)] with x h1 h2 h3 h4
    exact ⟨h1, h2.1, h3, h4⟩
  have hkey : ∀ x, x ∈ d.active i → (d.e x).chain →
      (∀ l, g l (d.Z i x) = d.earlier i l x) → (∀ l, x ∈ d.active l → R l (d.Z l x) = d.s l x) →
      (x ∈ E ↔ d.Z i x ∈ B) ∧ (x ∈ E →
        x ∈ d.active j ∧ d.time j x ≤ d.time i x ∧ d.s j x + t < d.s i x) := by
    intro x hxi hc hgx hRx
    have hmono : MonotoneOn (d.e x).A (d.e x).I := hc.1.2.2.2.2.2.1
    have hI : ∀ l, x ∈ d.active l → d.time l x ∈ (d.e x).I :=
      fun l hl => (show (d.e x).occurs (d.labels l) from hl).1.1
    have hlt : ∀ a b, x ∈ d.active a → x ∈ d.active b → d.s a x < d.s b x →
        d.time a x < d.time b x := by
      intro a b ha hb h
      by_contra hab
      exact absurd (hmono (hI b hb) (hI a ha) (le_of_not_gt hab)) (not_le.2 h)
    have hsome : ∀ l, x ∈ d.active l → d.time l x ≤ d.time i x →
        g l (d.Z i x) = some (d.Z l x, d.turn l x - d.turn i x, d.pin l x - d.pin i x) := by
      intro l hl hle
      rw [hgx l]
      exact if_pos ⟨hl, hle⟩
    have hne : ∀ l, g l (d.Z i x) ≠ none → x ∈ d.active l ∧ d.time l x ≤ d.time i x := by
      intro l h
      rw [hgx l] at h
      by_contra hn
      exact h (if_neg hn)
    have hvals : ∀ l, x ∈ d.active l → d.time l x ≤ d.time i x →
        v l (d.Z i x) = d.s l x ∧ w l (d.Z i x) = d.time l x := by
      intro l hl hle
      constructor
      · simp only [hv]; rw [hsome l hl hle]; exact hRx l hl
      · simp only [hw]; rw [hsome l hl hle]; rfl
    have huv : u (d.Z i x) = v j (d.Z i x) := rfl
    have hRi : R i (d.Z i x) = d.s i x := hRx i hxi
    have hz1 : (d.Z i x).1 = d.time i x := rfl
    have ht0 : (0:ℝ) ≤ t := t.2
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ⟨hj, -, hs, hmin⟩
      have hji : d.time j x ≤ d.time i x := (hlt j i hj hxi (by linarith)).le
      have huj : u (d.Z i x) = d.s j x := huv.trans (hvals j hj hji).1
      refine ⟨?_, ?_, fun l hl hgl h => ?_⟩
      · rw [hsome j hj hji]; exact Option.some_ne_none _
      · rw [huj, hRi]; exact hs
      · obtain ⟨hla, hle⟩ := hne l hgl
        rw [huj, (hvals l hla hle).1] at h
        rw [hz1, (hvals l hla hle).2]
        exact hmin l hl hla h
    · rintro ⟨hgj, hs, hmin⟩
      obtain ⟨hj, hji⟩ := hne j hgj
      have huj : u (d.Z i x) = d.s j x := huv.trans (hvals j hj hji).1
      rw [huj, hRi] at hs
      refine ⟨hj, hxi, hs, fun l hl hla h => ?_⟩
      by_cases hle : d.time l x ≤ d.time i x
      · have h' := hmin l hl (by rw [hsome l hla hle]; exact Option.some_ne_none _)
          (by rw [huj, (hvals l hla hle).1]; exact h)
        rwa [hz1, (hvals l hla hle).2] at h'
      · exact Or.inl (lt_of_not_ge hle)
    · rintro ⟨hj, -, hs, -⟩
      exact ⟨hj, (hlt j i hj hxi (by linarith)).le, hs⟩
  have hEae : ∀ᵐ x ∂d.law P i, x ∈ E ↔ x ∈ d.Z i ⁻¹' B := by
    filter_upwards [hgood] with x hx
    exact (hkey x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2).1
  refine ⟨⟨d.Z i ⁻¹' B, ⟨B, hBm, rfl⟩, hEae⟩, ?_⟩
  have hsub : E ⊆ d.active i := fun x hx => hx.2.1
  have hle : P.restrict E ≤ d.law P i := Measure.restrict_mono hsub le_rfl
  refine ⟨hZ.mono_measure hle, ?_⟩
  set a : ℝ × Y × CircleWord → ℝ × Y × CircleWord :=
    fun z => (g j z).elim z (fun q => q.1) with ha
  set k : ℝ × Y × CircleWord → ℤ := fun z => (g j z).elim 0 (fun q => -q.2.1) with hk
  have ham : Measurable a := measurable_option_elim' (hg j) measurable_fst measurable_id
  have hkm : Measurable k :=
    (measurable_option_elim (measurable_fst.comp measurable_snd).neg 0).comp (hg j)
  set vw : CircleWord → ℝ := fun c => (c.data[0]?).elim 0 (fun q => q.1) with hvw
  have hcw : Measurable (fun c : CircleWord => (c.w, c.data)) := comap_measurable _
  have hvwm : Measurable vw := by
    have h1 : Measurable (fun l : List (ℝ × ℝ × ℤ) => l[0]?) :=
      (measurable_pi_apply 0).comp (comap_measurable (fun l : List (ℝ × ℝ × ℤ) =>
        fun i : ℕ => l[i]?))
    exact (measurable_option_elim measurable_fst 0).comp
      (h1.comp (measurable_snd.comp hcw))
  have hwm' : Measurable (fun c : CircleWord => c.w) := measurable_fst.comp hcw
  have hrw : Measurable (fun z => (Rr z).2.2.2.1) :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hRr)))
  have hrv : Measurable (fun z => (Rr z).2.2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp hRr)))
  set Pz : ℝ × Y × CircleWord → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0 → ℝ) × ℝ≥0∞ := fun z =>
    (fun r => dyEval (Rr z).2.2.2.1 (u z + ((min t r : ℝ≥0) : ℝ)) -
        dyEval (Rr z).2.2.2.1 (u z) + (a z).2.2.w,
      fun m r => if m = 0 then dyEval (Rr z).2.2.2.2 (u z + ((min t r : ℝ≥0) : ℝ)) -
        dyEval (Rr z).2.2.2.2 (u z) + vw (a z).2.2 else 0, ⊤) with hPz
  have hPm : Measurable Pz := by
    rw [hPz]
    have ha2 : Measurable (fun z => (a z).2.2) := measurable_snd.comp (measurable_snd.comp ham)
    refine Measurable.prodMk (Measurable.of_eval fun r => ?_)
      (Measurable.prodMk (Measurable.of_eval fun m => Measurable.of_eval fun r => ?_)
        measurable_const)
    · exact ((measurable_dyEval hrw (hum.add_const _)).sub (measurable_dyEval hrw hum)).add
        (hwm'.comp ha2)
    · by_cases hm : m = 0
      · simp only [if_pos hm]
        exact ((measurable_dyEval hrv (hum.add_const _)).sub (measurable_dyEval hrv hum)).add
          (hvwm.comp ha2)
      · simp only [if_neg hm]
        exact measurable_const
  refine ⟨fun z => (a z, Pz z, k z, u z, R i z),
    ham.prodMk (hPm.prodMk (hkm.prodMk (hum.prodMk (hR i)))), ?_⟩
  have hEnm : NullMeasurableSet E (d.law P i) :=
    (hZ.nullMeasurableSet_preimage hBm).congr
      (Filter.EventuallyEq.symm (Filter.eventuallyEq_set.2 hEae))
  have hQE : (d.law P i).restrict E = P.restrict E := by
    rw [InwardSurvey.law, Measure.restrict_restrict₀ hEnm, inter_eq_left.2 hsub]
  rw [← hQE]
  filter_upwards [ae_restrict_of_ae (s := E) hgood, ae_restrict_of_ae (s := E) hRrae,
    ae_restrict_mem₀ hEnm] with x hx hrec hxE
  obtain ⟨hxi, hc, hgx, hRx⟩ := hx
  obtain ⟨hj, hji, hs⟩ := (hkey x hxi hc hgx hRx).2 hxE
  have hsome : g j (d.Z i x) = some (d.Z j x, d.turn j x - d.turn i x, d.pin j x - d.pin i x) := by
    rw [hgx j]; exact if_pos ⟨hj, hji⟩
  have haz : a (d.Z i x) = d.Z j x := by simp only [ha]; rw [hsome]; rfl
  have hkz : k (d.Z i x) = d.turn i x - d.turn j x := by
    simp only [hk]; rw [hsome]; exact neg_sub _ _
  have huz : u (d.Z i x) = d.s j x := by simp only [hu]; rw [hsome]; exact hRx j hj
  have hRi : R i (d.Z i x) = d.s i x := hRx i hxi
  have hPz' : Pz (d.Z i x) = (d.tail j x).past t := by
    set e := d.e x with he
    have hw : Continuous e.w := continuousOn_univ.1 hc.2.1.1
    have hv' : Continuous e.v := continuousOn_univ.1 hc.2.1.2.1
    set c : ℝ := e.w (d.s i x) - fracTurn (e.w (d.s i x)) with hcdef
    have hW : (Rr (d.Z i x)).2.2.2.1 = fun r => e.w (min (d.s i x) r) - c := by rw [hrec]; rfl
    have hV : (Rr (d.Z i x)).2.2.2.2 = fun r => e.v (min (d.s i x) r) - c := by rw [hrec]; rfl
    have hWc : Continuous (fun r => e.w (min (d.s i x) r) - c) :=
      (hw.comp (continuous_const.min continuous_id)).sub continuous_const
    have hVc : Continuous (fun r => e.v (min (d.s i x) r) - c) :=
      (hv'.comp (continuous_const.min continuous_id)).sub continuous_const
    have ht0 : (0:ℝ) ≤ t := t.2
    have h1 : ∀ r : ℝ≥0, min (d.s i x) (d.s j x + ((min t r : ℝ≥0) : ℝ)) =
        d.s j x + ((min t r : ℝ≥0) : ℝ) := by
      intro r
      have : ((min t r : ℝ≥0) : ℝ) ≤ t := NNReal.coe_le_coe.2 (min_le_left _ _)
      exact min_eq_right (by linarith)
    have h2 : min (d.s i x) (d.s j x) = d.s j x := min_eq_right (by linarith)
    have hword : (d.Z j x).2.2.w = e.w (d.s j x) + d.turn j x * fullTurn := rfl
    have hword' : vw (d.Z j x).2.2 = e.v (d.s j x) + d.turn j x * fullTurn := rfl
    have hlife : (d.tail j x).life = ⊤ := rfl
    simp only [hPz, Radial.past, haz, huz, hW, hV, dyEval_of_continuous hWc,
      dyEval_of_continuous hVc, h1, h2, hword, hword', hlife]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext r
      show _ = e.w (d.s j x + ((min t r : ℝ≥0) : ℝ)) + d.turn j x * fullTurn
      ring
    · funext m r
      show _ = if m = 0 then
        e.v (d.s j x + ((min t r : ℝ≥0) : ℝ)) + d.turn j x * fullTurn else 0
      by_cases hm : m = 0
      · simp only [if_pos hm]; ring
      · simp only [if_neg hm]
    · simp
  show (a (d.Z i x), Pz (d.Z i x), k (d.Z i x), u (d.Z i x), R i (d.Z i x)) = _
  rw [haz, hPz', hkz, huz, hRi]

end IGBlueprint.Lib.N34_2
