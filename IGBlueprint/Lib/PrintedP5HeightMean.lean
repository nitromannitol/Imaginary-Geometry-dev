import IGBlueprint.Lib.PrintedP5NearSet
import IGBlueprint.Lib.PrintedP5ReadLimit
import IGBlueprint.Lib.PrintedP5ReadProper
import IGBlueprint.Lib.PrintedP5ReadPlane
import IGBlueprint.Lib.PrintedP5Finite
import IGBlueprint.Lib.PrintedP5HeightLine
import IGBlueprint.Lib.PrintedP5A4Joint
import IGBlueprint.Lib.PrintedP5A9
import IGBlueprint.Lib.N30_2FinAeFine
import IGBlueprint.Lib.N30_2FinC1
import IGBlueprint.Lib.N24_3FinPush

/-!
# IG IV, Theorem 1.7: the mean of a stopped line is a function of the line and its height

`mean_of_height`: the mean of the field off one line, up to the gauge, is a measurable function of the stopped line and
of the height at a reference size. In the plane the height is not needed.

The steps are stated for any number of lines, so that they serve two lines as well:
* `heightMean_near`: two means with readings on the same stopped lines, whose constants differ by the same number `k`
  on every line, differ by nearly `k` near the lines, in every component;
* `heightMean_recover`: if any two good samples with the same record have means which differ near the set by a multiple
  of the period, zero in a proper domain, then the mean up to the gauge is a function of the record;
* `heightMean_core`: the same for the record made of the stopped lines and a pair of integers, on an event which is
  read from the stopped lines. Off this event the mean itself is added to the record, so nothing is claimed there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N46_2Fin (Arcy arcy_of_cont)

variable {b : Background} {p : Seed}

/-! ## The background -/

/-- The domain is connected. -/
theorem heightMean_connected (hb : offCoreFits b p) : IsConnected (points b.U) := by
  rcases hb with ⟨hb, -⟩ | rfl
  · exact hb.2.1
  · exact (isConnected_univ : IsConnected (univ : Set ℂ))

/-- Two fields which agree up to the gauge differ by a multiple of the period, by zero in a proper domain. -/
theorem heightMean_pin (hb : offCoreFits b p) (hP : 0 < period p.q) {h h' : Fld b.U}
    (he : b.gauge.pin h = b.gauge.pin h') :
    ∃ j : ℤ, h' = IGBlueprint.shift h (j * period p.q) ∧ (b.U ≠ ⊤ → j = 0) := by
  rcases hb with ⟨hb, hU⟩ | rfl
  · rcases hb.1 with ⟨-, -, -, hg⟩ | ⟨hg, -⟩
    · rw [hg] at he
      change h = h' at he
      exact ⟨0, by rw [he, Int.cast_zero, zero_mul, N25_2Pin.shift_zero], fun _ => rfl⟩
    · exact absurd hg hU
  · change (reduceField (period p.q) h).rep = (reduceField (period p.q) h').rep at he
    have hr : reduceField (period p.q) h = reduceField (period p.q) h' := by
      have h1 := congrArg (reduceField (U := (Background.plane (period p.q)).U) (period p.q)) he
      exact ((N21_2.reduce_rep hP (reduceField (period p.q) h)).symm.trans h1).trans
        (N21_2.reduce_rep hP (reduceField (period p.q) h'))
    have hj : ∃ j : ℤ, h' = IGBlueprint.shift h (j * period p.q) := by
      have h1 := Quot.eqvGen_exact hr
      clear he hr
      induction h1 with
      | rel x y h => exact h
      | refl x => exact ⟨0, by rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]⟩
      | symm x y _ ih =>
        obtain ⟨j, hj⟩ := ih
        refine ⟨-j, ?_⟩
        rw [hj, N25_2Pin.shift_shift, Int.cast_neg, neg_mul, add_neg_cancel, N25_2Pin.shift_zero]
      | trans x y z _ _ ih1 ih2 =>
        obtain ⟨j, hj⟩ := ih1
        obtain ⟨l, hl⟩ := ih2
        exact ⟨j + l, by rw [hl, hj, N25_2Pin.shift_shift, Int.cast_add, add_mul]⟩
    obtain ⟨j, hj⟩ := hj
    exact ⟨j, hj, fun h => absurd rfl h⟩

/-- Almost surely a mean has at most logarithmic growth in every half-disk chart at its set. -/
theorem heightMean_log (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) {Y : Type} [MeasurableSpace Y]
    {R : Fld b.U → Y} {A : Fld b.U → Window} {M : Fld b.U → Fld b.U} {K : Fld b.U → Set ℂ}
    (hA : ∀ᵐ f ∂b.law, b.allowed (A f)) (hs : SplitMean b b.law (readSigma b.law R) id A M)
    (hK : ∀ᵐ f ∂b.law, IsCompact (K f) ∧ K f ⊆ points b.U ∧ HarmonicDist (M f) (points b.U \ K f)) :
    ∀ᵐ f ∂b.law, ∀ L ⊆ points b.U, IsCompact L → ∀ g r, bankChart (points b.U \ K f) r g →
      MapsTo g (halfDisk r) L → chartBound (hvalue (M f) ∘ g) r := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hk
  have hv := valid_core hb hk
  have hid : HasLawOn b.law id b.law := ⟨aemeasurable_id, Measure.map_id⟩
  have hG := N21_3.readSigma_le b.law R
  rcases hb with ⟨hb, -⟩ | rfl
  · exact N30_2Fin.ae_log N30_2FinC1.plane_mean hb hG
      (hA.mono fun f hf => ⟨hf.1, N25_3Fin.adm_allowed hv hf⟩) hid hs hK
  · have e : ∀ f, points (⊤ : Window) \ K f = (K f)ᶜ := fun f => (compl_eq_univ_sdiff (K f)).symm
    have hgood := N30_2FinC1.plane_mean (readSigma (Background.plane (period p.q)).law R)
      (Background.plane (period p.q)).law (period p.q) id M A K (N26_1.period_pos hk) hG hid
      (hA.mono fun f hf => N25_3Fin.adm_allowed hv hf) hs
      (hK.mono fun f hf => ⟨hf.1, e f ▸ hf.2.2⟩) (fun _ => 0)
    filter_upwards [hgood] with f hf L _ hLc g r h1 h2
    exact hf.log L hLc g r (e f ▸ h1) h2

/-! ## The mean is a function of the record -/

/-- **The mean up to the gauge is a function of the record**, if two good samples with the same record have means which
differ near the set by a multiple of the period, by zero in a proper domain. -/
theorem heightMean_recover (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] {R : Fld b.U → Y} (hR : AEMeasurable R b.law) {A : Fld b.U → Window}
    {M : Fld b.U → Fld b.U}
    (hM : SplitMean b b.law (readSigma b.law fun f => (R f, b.gauge.pin (M f))) id A M)
    {K : Y → Set ℂ} (hK : ∀ O : Window, MeasurableSet {r | K r ⊆ points O})
    (hA : ∀ᵐ f ∂b.law, IsCompact (K (R f)) ∧ (K (R f)).Nonempty ∧ K (R f) ⊆ points b.U ∧
      dimH (K (R f)) < ENNReal.ofReal (7 / 4 : ℝ) ∧ points (A f) = points b.U \ K (R f) ∧ b.allowed (A f))
    {E : Set (Fld b.U)} (hE : ∀ᵐ f ∂b.law, f ∈ E)
    (hnear : ∀ x ∈ E, ∀ y ∈ E, R x = R y → ∃ n : ℤ, (b.U ≠ ⊤ → n = 0) ∧
      ∀ w ∈ points b.U \ K (R x), ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K (R x) ⊆ O ∧
        ∀ z ∈ connectedComponentIn (points b.U \ K (R x)) w ∩ O, |hvalue (M x - M y) z - n * period p.q| ≤ a) :
    Recovers b.law R fun f => b.gauge.pin (M f) := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hk
  have : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn _
  have hv := valid_core hb hk
  rcases hb with ⟨hb, hU⟩ | rfl
  · rcases N25_1Fin.bg_cases hb with ⟨-, U, m, rfl, h1, h2, h3⟩ | ⟨h, -⟩
    swap
    · exact absurd h hU
    have hU' : U ≠ ⊤ := hU
    have hlaw : (Background.proper U m).law = gffLaw U m := by
      simp only [Background.law, Background.proper]
      exact ite_eq_right hU'
    have hh : HasLawOn (Background.proper U m).law (id : Fld U → Fld U) (gffLaw U m) :=
      ⟨aemeasurable_id, Measure.map_id.trans hlaw⟩
    refine read_of_near_proper h1 hU' h3 h2 (N26_1Fin.stdAe_std _) hh hR hM hK
      (hA.mono fun f hf => ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩) hE ?_
    intro x hx y hy hxy w hw a ha
    obtain ⟨n, hn, hz⟩ := hnear x hx y hy hxy
    obtain ⟨O, hO, hKO, h4⟩ := hz w hw a ha
    refine ⟨O, hO, hKO, fun z hz' => ?_⟩
    have h5 := h4 z hz'
    rw [hn hU, Int.cast_zero, zero_mul, sub_zero] at h5
    exact h5
  · have e : ∀ S : Set ℂ, points (Background.plane (period p.q)).U \ S = Sᶜ := fun S =>
      (compl_eq_univ_sdiff S).symm
    refine read_of_near_plane (N26_1.period_pos hk) (N26_1Fin.stdAe_std _)
      (⟨aemeasurable_id, Measure.map_id⟩ : HasLawOn _ id _) hR hM
      (hA.mono fun f hf => ⟨hf.1, hf.2.1, hf.2.2.2.1, hf.2.2.2.2.1.trans (e _),
        N25_3Fin.adm_allowed hv hf.2.2.2.2.2⟩) hE ?_
    intro x hx y hy hxy
    obtain ⟨n, -, hz⟩ := hnear x hx y hy hxy
    refine ⟨n, fun w hw a ha => ?_⟩
    simp only [e] at hz
    exact hz w hw a ha

/-- **The mean up to the gauge is a function of the stopped lines and the integers which are seen**, on an event `Q`
which is read from the stopped lines. -/
theorem heightMean_core (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) {Y : Type} [MeasurableSpace Y]
    [StandardBorelSpace Y] {H : Fld b.U → Y} {A : Fld b.U → Window} {M : Fld b.U → Fld b.U}
    (hM : LocalRecord b H A M) {K : Y → Set ℂ} (hK : ∀ O : Window, MeasurableSet {r | K r ⊆ points O})
    (hA : ∀ᵐ f ∂b.law, IsCompact (K (H f)) ∧ (K (H f)).Nonempty ∧ K (H f) ⊆ points b.U ∧
      dimH (K (H f)) < ENNReal.ofReal (7 / 4 : ℝ) ∧ points (A f) = points b.U \ K (H f) ∧ b.allowed (A f))
    {Q : Set Y} (hQ : MeasurableSet Q) {c : Fld b.U → ℤ × ℤ} (hc : Measurable c)
    (hread : ∃ g : Y × Fld b.U → ℤ × ℤ, Measurable g ∧ ∀ᵐ f ∂b.law, H f ∈ Q → c f = g (H f, b.gauge.pin (M f)))
    {E : Set (Fld b.U)} (hE : ∀ᵐ f ∂b.law, f ∈ E)
    (hnear : ∀ x ∈ E, ∀ y ∈ E, H x = H y → H x ∈ Q → c x = c y → IsCompact (K (H x)) → K (H x) ⊆ points b.U →
      HarmonicDist (M x) (points b.U \ K (H x)) → HarmonicDist (M y) (points b.U \ K (H x)) →
      (∀ L ⊆ points b.U, IsCompact L → ∀ g r, bankChart (points b.U \ K (H x)) r g → MapsTo g (halfDisk r) L →
        chartBound (hvalue (M x) ∘ g) r) →
      (∀ L ⊆ points b.U, IsCompact L → ∀ g r, bankChart (points b.U \ K (H x)) r g → MapsTo g (halfDisk r) L →
        chartBound (hvalue (M y) ∘ g) r) →
      ∃ n : ℤ, (b.U ≠ ⊤ → n = 0) ∧
        ∀ w ∈ points b.U \ K (H x), ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K (H x) ⊆ O ∧
          ∀ z ∈ connectedComponentIn (points b.U \ K (H x)) w ∩ O, |hvalue (M x - M y) z - n * period p.q| ≤ a) :
    ∃ g : Y × ℤ × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, H f ∈ Q → b.gauge.pin (M f) = g (H f, c f) := by
  have : IsProbabilityMeasure b.law := Bgd.isProb (bgd_of_fits hb) hp hk
  have : StandardBorelSpace (Fld b.U) := LQGMetric.standardBorelSpace_distOn _
  have hHm : AEMeasurable H b.law := hM.reads.1
  have hpm : AEMeasurable (fun f => b.gauge.pin (M f)) b.law := hM.mean.2.2.1.1
  obtain ⟨g₁, hg₁, hge⟩ := hread
  -- the record: the integers on the event, the mean off the event
  set Φ : Y × (ℤ × ℤ) × Fld b.U → Y × (ℤ × ℤ) × Fld b.U := fun t =>
    (t.1, if t.1 ∈ Q then (t.2.1, 0) else (0, t.2.2)) with hΦdef
  have hΦ : Measurable Φ := measurable_fst.prodMk (Measurable.ite (measurable_fst hQ)
    ((measurable_fst.comp measurable_snd).prodMk measurable_const)
    (measurable_const.prodMk (measurable_snd.comp measurable_snd)))
  set R : Fld b.U → Y × (ℤ × ℤ) × Fld b.U := fun f => Φ (H f, c f, b.gauge.pin (M f)) with hRdef
  have hR : AEMeasurable R b.law := hΦ.comp_aemeasurable (hHm.prodMk (hc.aemeasurable.prodMk hpm))
  have hσ : (readSigma b.law fun f => (H f, b.gauge.pin (M f))) =
      readSigma b.law fun f => (R f, b.gauge.pin (M f)) := by
    refine N24_3Fin.readSigma_eq (G := fun t : Y × Fld b.U => (Φ (t.1, g₁ t, t.2), t.2))
      (G' := fun t : (Y × (ℤ × ℤ) × Fld b.U) × Fld b.U => (t.1.1, t.2))
      ((hΦ.comp (measurable_fst.prodMk (hg₁.prodMk measurable_snd))).prodMk measurable_snd)
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd) ?_ (ae_of_all _ fun _ => rfl)
    filter_upwards [hge] with f hf
    refine Prod.ext (Prod.ext rfl ?_) rfl
    show (if H f ∈ Q then (c f, (0 : Fld b.U)) else (0, b.gauge.pin (M f))) =
      if H f ∈ Q then (g₁ (H f, b.gauge.pin (M f)), (0 : Fld b.U)) else (0, b.gauge.pin (M f))
    by_cases h : H f ∈ Q
    · rw [ite_eq_left h, ite_eq_left h, hf h]
    · rw [ite_eq_right h, ite_eq_right h]
  have hS := hM.mean
  rw [hσ] at hS
  have hharm : ∀ᵐ f ∂b.law, HarmonicDist (M f) (points b.U \ K (H f)) := by
    filter_upwards [hS.2.2.2.1, hA] with f h1 h2
    rwa [h2.2.2.2.2.1] at h1
  have hlog := heightMean_log hb hp hk (K := fun f => K (H f)) (hA.mono fun f hf => hf.2.2.2.2.2) hS
    (by filter_upwards [hA, hharm] with f h1 h2 using ⟨h1.1, h1.2.2.1, h2⟩)
  obtain ⟨-, g₀, hg₀, he⟩ := heightMean_recover hb hp hk (R := R) hR hS (K := fun t => K t.1)
    (fun O => measurable_fst (hK O)) hA
    (E := {f | f ∈ E ∧ IsCompact (K (H f)) ∧ K (H f) ⊆ points b.U ∧ HarmonicDist (M f) (points b.U \ K (H f)) ∧
      ∀ L ⊆ points b.U, IsCompact L → ∀ g r, bankChart (points b.U \ K (H f)) r g → MapsTo g (halfDisk r) L →
        chartBound (hvalue (M f) ∘ g) r})
    (by filter_upwards [hE, hA, hharm, hlog] with f h1 h2 h3 h4 using ⟨h1, h2.1, h2.2.2.1, h3, h4⟩) (by
      rintro x ⟨x1, x2, x3, x4, x5⟩ y ⟨y1, y2, y3, y4, y5⟩ hxy
      have hH : H x = H y := congrArg Prod.fst hxy
      have h2 : (if H x ∈ Q then (c x, (0 : Fld b.U)) else (0, b.gauge.pin (M x))) =
          if H y ∈ Q then (c y, (0 : Fld b.U)) else (0, b.gauge.pin (M y)) := congrArg Prod.snd hxy
      rw [← hH] at h2 y4 y5
      by_cases hx : H x ∈ Q
      · rw [ite_eq_left hx, ite_eq_left hx] at h2
        exact hnear x x1 y y1 hH hx (congrArg Prod.fst h2) x2 x3 x4 y4 x5 y5
      · rw [ite_eq_right hx, ite_eq_right hx] at h2
        obtain ⟨j, hj, hj0⟩ := heightMean_pin hb (N26_1.period_pos hk) (congrArg Prod.snd h2)
        refine ⟨-j, fun hU => by rw [hj0 hU, neg_zero], fun w _ a ha => ⟨univ, isOpen_univ, subset_univ _, ?_⟩⟩
        intro z hz
        have hzA : z ∈ points b.U \ K (H x) := connectedComponentIn_subset _ _ hz.1
        have hop : IsOpen (points b.U \ K (H x)) := b.U.isOpen.sdiff x2.isClosed
        rw [N30_2Fin.HD.value_sub hop sdiff_subset x4 y4 hzA, hj,
          N30_2Fin.HD.value_shift hop sdiff_subset x4 _ hzA, Int.cast_neg]
        rw [show hvalue (M x) z - (hvalue (M x) z + j * period p.q) - -(j : ℝ) * period p.q = 0 by ring, abs_zero]
        exact ha.le)
  refine ⟨fun t => g₀ (t.1, t.2, 0),
    hg₀.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)), ?_⟩
  filter_upwards [he] with f hf hfQ
  have h1 : R f = (H f, c f, 0) := by
    show (H f, if H f ∈ Q then (c f, (0 : Fld b.U)) else (0, b.gauge.pin (M f))) = _
    rw [ite_eq_left hfQ]
  rw [h1] at hf
  exact hf.symm

/-! ## The lines -/

/-- **Two means with readings on the same stopped lines.** If on every line the two constants differ by the same number
`k`, then the means differ by nearly `k` near the set, in every component. -/
theorem heightMean_near {m : ℕ} {U : Window} (hUc : IsConnected (points U)) {W : Fin m → ArcRule}
    {q v c c' S : Fin m → ℝ} {a a' : Fin m → OffRay} {K : Set ℂ} {M M' : Fld U} {k : ℝ}
    (ha : ∀ i, Arcy (a i)) (ha' : ∀ i, Arcy (a' i)) (hS : ∀ i, 0 < S i)
    (hs : ∀ i, ∃ t : ℝ, 0 ≤ t ∧ (a' i).size t = S i) (h : ∀ i, offStopped (a i) (S i) = offStopped (a' i) (S i))
    (hq : ∀ i, 0 < q i) (hqS : ∀ i, q i ≤ S i)
    (hr : ∀ i, offRead p (W i) (q i) (a i) (Icc 0 (offTime (a i) (S i))) (v i) (c i) K M)
    (hr' : ∀ i, offRead p (W i) (q i) (a' i) (Icc 0 (offTime (a' i) (S i))) (v i) (c' i) K M')
    (hk : ∀ i, c i - c' i = k) (hK : IsCompact K) (hKU : K ⊆ points U)
    (hM : HarmonicDist M (points U \ K)) (hM' : HarmonicDist M' (points U \ K))
    (hlog : ∀ L ⊆ points U, IsCompact L → ∀ g r, bankChart (points U \ K) r g → MapsTo g (halfDisk r) L →
      chartBound (hvalue M ∘ g) r)
    (hlog' : ∀ L ⊆ points U, IsCompact L → ∀ g r, bankChart (points U \ K) r g → MapsTo g (halfDisk r) L →
      chartBound (hvalue M' ∘ g) r)
    (hfin : ∀ V : Window, smoothBoundary V → insideCompactly V U → K ⊆ points V →
      ∀ A, IsComp (points V \ K) A → finiteExceptions (fun i => (a' i).front (offTime (a' i) (S i))) V A)
    (x : ℂ) {e : ℝ} (he : 0 < e) :
    ∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ connectedComponentIn (points U \ K) x ∩ O, |hvalue (M - M') z - k| ≤ e := by
  refine near_set (α := fun i => (a' i).pos) (T := fun i => offTime (a' i) (S i)) hUc hK hKU hM hM' hlog hlog'
    (fun i => offTime_pos (ha' i) (hS i) (hs i)) (fun i => Complex.continuous_exp.comp (ha' i).1)
    (fun i t ht => (ha' i).2 t ht) hfin (fun i s r hs0 hsr hrT hi f R hf hfr hm => ?_) x he
  rw [← hk i]
  exact read_limit (ha' i) (ha i) (hS i) (hs i) (h i).symm (hq i) (hqS i) (hr' i) (hr i) hs0 hsr hrT hi hf hfr hm

/-- The trace of a line up to the time of its size is the stopped line. -/
theorem heightMean_trace {a : OffRay} (ha : Arcy a) (S : ℝ) :
    (a.front (offTime a S)).finiteTrace = offSet (offStopped a S) := by
  have hc : Continuous a.pos := Complex.continuous_exp.comp ha.1
  rw [front_arc, finiteTrace_arc (offTime_nonneg a S) hc.continuousOn,
    offSet_stopped ha.1]

/-- The fronts of a line at positive times are fronts of the chosen line at positive times. -/
theorem heightMean_fronts (hb : offCoreFits b p) (hp : p.good) (hk : flowing p.q) {u : ℂ} {v : ℝ}
    {F : Fld b.U → OffRay} (hu : Complex.exp u ∈ points b.U) (hF : OffGraph b p u v F) :
    ∀ᵐ f ∂b.law, ∀ t > 0, ∃ t' > 0, (F f).front t = (offGraph b p u v f).front t' := by
  filter_upwards [hF.2, (Bgd.offGraph (bgd_of_fits hb) hp hk v hu).2] with f h1 h2 t ht
  have hs : (F f).front '' Ici 0 = (offGraph b p u v f).front '' Ici 0 := h1.2 _ h2.1
  have hm : (F f).front t ∈ (offGraph b p u v f).front '' Ici 0 := by
    rw [← hs]
    exact mem_image_of_mem _ (show (0 : ℝ) ≤ t from ht.le)
  obtain ⟨t', ht', e⟩ := hm
  have h0 : (0 : ℝ) ≤ t' := ht'
  refine ⟨t', h0.lt_of_ne fun h3 => ?_, e.symm⟩
  -- at time zero the front is one point, but the line is simple near every positive time
  subst h3
  have a1 : Arcy (F f) := arcy_of_cont h1.1
  have a2 : Arcy (offGraph b p u v f) := arcy_of_cont h2.1
  have c1 : Continuous (F f).pos := Complex.continuous_exp.comp a1.1
  have c2 : Continuous (offGraph b p u v f).pos := Complex.continuous_exp.comp a2.1
  have e1 : (F f).pos '' Icc 0 t = (offGraph b p u v f).pos '' Icc 0 0 := by
    have h4 := congrArg Curve.finiteTrace e.symm
    rwa [front_arc, front_arc, finiteTrace_arc ht.le c1.continuousOn,
      finiteTrace_arc le_rfl c2.continuousOn] at h4
  rw [Icc_self, image_singleton] at e1
  obtain ⟨d, hd, -, hi⟩ := a1.2 t ht
  have h5 : max 0 (t - d) < t := max_lt ht (by linarith)
  have h6 : (F f).pos (max 0 (t - d)) = (F f).pos t := by
    have m1 : (F f).pos (max 0 (t - d)) ∈ (F f).pos '' Icc 0 t := mem_image_of_mem _ ⟨le_max_left _ _, h5.le⟩
    have m2 : (F f).pos t ∈ (F f).pos '' Icc 0 t := mem_image_of_mem _ ⟨ht.le, le_rfl⟩
    rw [e1] at m1 m2
    exact (mem_singleton_iff.1 m1).trans (mem_singleton_iff.1 m2).symm
  exact h5.ne (hi ⟨le_max_right _ _, by linarith⟩ ⟨by linarith, by linarith⟩ h6)

/-- Whether a stopped line stays in a window is read from the stopped line. -/
theorem heightMean_inside (O : Window) : MeasurableSet {c : Curve | offSet c ⊆ points O} := by
  have e : {c : Curve | offSet c ⊆ points O} = {c : Curve | Disjoint (offSet c) (points O)ᶜ} := by
    ext c
    exact disjoint_compl_right_iff_subset.symm
  rw [e]
  exact measurableSet_disjoint_offSet O.isOpen.isClosed_compl

section One

variable {u : ℂ} {v : ℝ} {F : Fld b.U → OffRay} {W : ArcRule} {N : ℝ → Fld b.U → ℤ}
  {T : Fld b.U → ℝ} {M : Fld b.U → Fld b.U}

/-- **The mean of a stopped line is a function of the stopped line and its height**, up to the gauge. -/
theorem mean_of_height (hb : offCoreFits b p) (hp : p.good) (hk : p.q < 4) (h0 : 0 ∈ points b.U)
    (hu : Complex.exp u ∈ points b.U) (hF : OffGraph b p u v F) (hN : IsHeight b p v F W N)
    (hT : LineStop b F T) (hM : LineMean b F T M) {q : ℝ} (hq : 0 < q) :
    ∃ g : Curve × ℤ → Fld b.U, Measurable g ∧ ∀ᵐ f ∂b.law, q ≤ T f →
      b.gauge.pin (M f) = g (offStopped (F f) (T f), if b.U = ⊤ then 0 else N q f) := by
  have hflow : flowing p.q := ⟨hp.1, hk⟩
  obtain ⟨m, -, hm0, hread⟩ := hN.line T hT M hM
  have hcm : Measurable fun f => ((if b.U = ⊤ then 0 else N q f : ℤ), (0 : ℤ)) := by
    refine Measurable.prodMk ?_ measurable_const
    split_ifs
    · exact measurable_const
    · exact hN.meas q
  have hsize : ∀ᵐ f ∂b.law, curveSize (offStopped (F f) (T f)) = T f := by
    filter_upwards [line_good hF, hT.2] with f h1 h2
    exact curveSize_stopped h1.1.1 h2.2
  obtain ⟨g, hg, hge⟩ := heightMean_core hb hp hflow (H := fun f => offStopped (F f) (T f)) hM (K := offSet)
    heightMean_inside
    (by
      filter_upwards [(line_facts hb hp hflow h0 hu hF hT).2.1, dimH_offLine hb hp hk hF] with f h1 h2
      exact ⟨h1.1, h1.2.1.nonempty, h1.2.2.1, h2.2 (T f), points_off h1.1, h1.2.2.2⟩)
    (Q := {c | q ≤ curveSize c}) (measurableSet_le measurable_const measurable_curveSize) hcm
    (by
      by_cases hU : b.U = ⊤
      · exact ⟨fun _ => (0, 0), measurable_const, ae_of_all _ fun f _ => by simp only [ite_eq_left hU]⟩
      · obtain ⟨g, hg, hge⟩ := read_height_of_mean hb hp hk hF hN hT hM hq hU
        refine ⟨fun t => (g t, 0), hg.prodMk measurable_const, ?_⟩
        filter_upwards [hge, hsize] with f h1 h2 h3
        simp only [ite_eq_right hU]
        rw [h1 ((show q ≤ curveSize (offStopped (F f) (T f)) from h3).trans_eq h2)])
    (E := {f | Arcy (F f) ∧ (0 < T f ∧ ∃ t : ℝ, 0 ≤ t ∧ (F f).size t = T f) ∧
      curveSize (offStopped (F f) (T f)) = T f ∧
      (q ≤ T f → offRead p W q (F f) (Icc 0 (offTime (F f) (T f))) v ((N q f + m f : ℤ) * period p.q)
        (offSet (offStopped (F f) (T f))) (M f)) ∧
      ∀ V : Window, smoothBoundary V → insideCompactly V b.U → offSet (offStopped (F f) (T f)) ⊆ points V →
        ∀ A, IsComp (points V \ offSet (offStopped (F f) (T f))) A →
          finiteExceptions (fun _ : Fin 1 => (F f).front (offTime (F f) (T f))) V A})
    (by
      filter_upwards [line_good hF, hT.2, hsize, hread q hq, heightMean_fronts hb hp hflow hu hF,
        ae_finiteExceptions (bgd_of_fits hb) hp hflow u v hu] with f h1 h2 h3 h4 h5 h6
      refine ⟨h1.1, h2, h3, h4, fun V hV hVU hKV A hA => ?_⟩
      obtain ⟨t', ht', e⟩ := h5 _ (offTime_pos h1.1 h2.1 h2.2)
      rw [← heightMean_trace h1.1, e] at hKV hA
      rw [e]
      exact h6 t' ht' V hV hVU hKV A hA)
    (by
      rintro x ⟨x1, x2, x3, x4, -⟩ y ⟨y1, y2, y3, y4, y5⟩ hxy hxQ hc hK hKU hMx hMy hlx hly
      have hxy : offStopped (F x) (T x) = offStopped (F y) (T y) := hxy
      have hTe : T x = T y := x3.symm.trans ((congrArg curveSize hxy).trans y3)
      have hqT : q ≤ T x := (show q ≤ curveSize (offStopped (F x) (T x)) from hxQ).trans_eq x3
      have r1 := x4 hqT
      have r2 := y4 (hTe ▸ hqT)
      rw [← hxy] at r2 y5
      have hxy' : offStopped (F x) (T x) = offStopped (F y) (T x) := by rw [hxy, hTe]
      rw [← hTe] at r2 y2 y5
      refine ⟨(N q x + m x) - (N q y + m y), fun hU => ?_, fun w _ a ha => ?_⟩
      · have h1 : (if b.U = ⊤ then 0 else N q x : ℤ) = if b.U = ⊤ then 0 else N q y := congrArg Prod.fst hc
        rw [ite_eq_right hU, ite_eq_right hU] at h1
        rw [h1, hm0 hU]
        simp
      · exact heightMean_near (m := 1) (heightMean_connected hb) (W := fun _ => W) (q := fun _ => q) (v := fun _ => v)
          (S := fun _ => T x) (a := fun _ => F x) (a' := fun _ => F y) (fun _ => x1) (fun _ => y1) (fun _ => x2.1)
          (fun _ => y2.2) (fun _ => hxy') (fun _ => hq) (fun _ => hqT) (fun _ => r1) (fun _ => r2)
          (fun _ => by push_cast; ring) hK hKU hMx hMy hlx hly y5 w ha)
  refine ⟨fun t => g (t.1, t.2, 0),
    hg.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)), ?_⟩
  filter_upwards [hge, hsize] with f h1 h2 h3
  exact h1 (show q ≤ curveSize (offStopped (F f) (T f)) from h2.symm ▸ h3)

end One

end IGBlueprint.PrintedP5
