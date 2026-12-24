import IGBlueprint.Lib.N78_OlfFinRea
import IGBlueprint.Lib.N78_OlfFinPin
import IGBlueprint.Lib.N78_FreeTimes
import IGBlueprint.Lib.N78_FirstAccess
import IGBlueprint.Lib.N77_5FinRay
import IGBlueprint.Lib.N77_0FinPca
import IGBlueprint.Lib.N11_2FinStaTube
import IGBlueprint.Lib.N27_4_ArcClock

/-!
# Order of lifts (78.1): the times of the two paths at the cut

Times outside the crossing piece are not in the region between the stub and the outer lines (`times_first`, `times_second`), and inside it both paths leave the stub
at a dense set of times (`free_first`, `free_second`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N78_OlfFin

open IGBlueprint IGBlueprint.AnnularCut IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N78_CrossPath IGBlueprint.Lib.N77_2Fin

variable {I : AnnularCut} {X : Curve} {s : Bool} {t₁ t₂ : ℝ} {β : ℝ → ℂ} {a b : Passage}

/-- The clock of a lifted path. -/
theorem clock_of (hc : Cuts a.pos) (hl : a.lifts X) : stubGeometry X ∧ ∃ o : ℝ ≃o ℝ, (∀ t, (coordinateRay X).η t = Complex.exp (a.pos (o t))) ∧
    Clock a.pos X ((coordinateRay X).capTime X ∘ o.symm) := by
  have hg : stubGeometry X := by
    obtain ⟨e, -, hB, -, -, hA⟩ := stub_of_lift hc hl
    exact hB.stub hA
  obtain ⟨o, ho⟩ := N78_FirstAccess.coord_eta hc hl
  refine ⟨hg, o, ho, hg.2.2.2.1.comp o.symm.strictMono, hg.2.2.2.2.1.comp o.symm.continuous, fun y => N77_5RayMeas.capTime_mem hg _, fun v hv => ?_, fun y => ?_⟩
  · obtain ⟨σ, hσ⟩ := N78_FreeTimes.capTime_surj hg hv
    exact ⟨o σ, by simp [hσ]⟩
  · simp only [Function.comp]
    rw [N78_TipFacts.run_capTime hg, ho, OrderIso.apply_symm_apply]

/-- The stub is in the fill. -/
theorem trace_fill (I : AnnularCut) : I.stub.trace ⊆ I.fill := fun _ hx hc => connectedComponentIn_subset _ _ hc hx

/-- The inner edge is sent to the stub. -/
theorem edge_trace (hm : I.stubMark) {z : ℂ} (hz : z.re = 0) : I.logPoint z ∈ I.stub.trace := by
  obtain ⟨m₁, m₂, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩, -⟩ := hm
  have hp : 0 < fullTurn := by unfold fullTurn; positivity
  set n : ℤ := ⌊(z.im - I.driver) / fullTurn⌋ with hn
  set y : ℝ := z.im - n * fullTurn with hy
  have e : I.logPoint z = I.logPoint (y * Complex.I) := by
    rw [← I.logPoint_deck n (y * Complex.I)]
    congr 1
    apply Complex.ext
    · simp [deck, hz]
    · simp [deck, hy]; ring
  have f1 := Int.floor_le ((z.im - I.driver) / fullTurn)
  have f2 := Int.lt_floor_add_one ((z.im - I.driver) / fullTurn)
  rw [← hn, le_div_iff₀ hp] at f1
  rw [← hn, div_lt_iff₀ hp] at f2
  rw [e]
  rcases le_total y I.force with h | h
  · obtain ⟨h3, h4⟩ := h1 y ⟨by rw [hy]; linarith, h⟩
    exact ⟨_, h3, h4.symm⟩
  · obtain ⟨h3, h4⟩ := h2 y ⟨h, by rw [hy]; linarith⟩
    exact ⟨_, h3, h4.symm⟩

theorem start_run (hI : I.marked) (l : Lifted I s X t₁ t₂ β) : X.run t₁ = startPt I s ∧ startPt I s = I.logPoint ((mark I s : ℂ) * Complex.I) := by
  have h2 : startPt I s = I.logPoint ((mark I s : ℂ) * Complex.I) := by
    cases s
    · exact hI.2.2.2.2.2.1.symm
    · rfl
  have h1 := l.reads 0 ⟨le_rfl, zero_le_one⟩
  rw [mul_zero, add_zero, l.start] at h1
  exact ⟨by rw [h2, h1], h2⟩

theorem between_sub (c : Curve) (x y : Sph) : (c.between x y).trace ⊆ c.trace := by
  have h0 := N4_1.firstTime_mem c {x}
  have h1 := N4_1.firstTime_mem c {y}
  unfold Curve.between Curve.part
  have hc : Continuous fun r : ℝ => c.run (c.firstTime {x} + (c.firstTime {y} - c.firstTime {x}) * r) :=
    (N17_2Window.continuous_run c).comp (by fun_prop)
  rw [N5_2.trace_ofFun hc.continuousOn]
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨_, ?_, rfl⟩
  constructor <;> nlinarith [h0.1, h0.2, h1.1, h1.2, hr.1, hr.2, mul_nonneg hr.1 h1.1, mul_nonneg (sub_nonneg.2 hr.2) h0.1,
    mul_nonneg hr.1 (sub_nonneg.2 h1.2), mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h0.2)]

/-- After the exit the path is on the outer lines. -/
theorem after_exit (l : Lifted I s X t₁ t₂ β) {v : ℝ} (hv : v ∈ Icc t₂ 1) : X.run v ∉ I.outer.region := by
  intro h
  have h1 : X.run v ∈ (X.part t₂ 1).trace := by
    rw [N15_1.trace_part X (l.times.1.trans l.times.2.1) l.times.2.2 le_rfl]; exact ⟨v, hv, rfl⟩
  rw [l.tail] at h1
  have h2 := connectedComponentIn_subset _ _ h
  refine h2 ?_
  cases s
  · exact Or.inl (between_sub _ _ _ h1)
  · exact Or.inr (between_sub _ _ _ h1)

theorem times_lt (hI : I.marked) (hm : I.stubMark) (l : Lifted I s X t₁ t₂ β) : t₁ < t₂ := by
  refine lt_of_le_of_ne l.times.2.1 fun e => ?_
  refine after_exit l ⟨le_rfl, l.times.2.2⟩ (hI.2.1 (trace_fill I ?_))
  rw [← e, (start_run hI l).1, (start_run hI l).2]
  exact edge_trace hm (by simp)

/-! ### The first path -/

variable {o : ℝ ≃o ℝ} {σ : ℝ}

/-- The exterior of the stub on the lifted line. -/
theorem fill_ex (hg : stubGeometry X) (hη : ∀ t, (coordinateRay X).η t = Complex.exp (a.pos (o t))) (hst : I.stub = orderedPrefix X σ) :
    I.fillᶜ = Ex (Complex.exp ∘ a.pos) (o σ) ∧ I.stub.trace = pt '' seg (Complex.exp ∘ a.pos) (o σ) := by
  have e : I.stub.trace = pt '' seg (Complex.exp ∘ a.pos) (o σ) := by
    rw [hst, show orderedPrefix X σ = (coordinateRay X).prefixTo σ from rfl, N27_1.PrefixState.trace_prefixTo hg.2.1]
    congr 1
    show insert 0 _ = insert 0 _
    rw [← o.image_Iic, image_image]
    congr 1
    exact image_congr fun t _ => hη t
  refine ⟨?_, e⟩
  show (connectedComponentIn I.stub.traceᶜ pole)ᶜᶜ = _
  rw [compl_compl, e]; rfl

theorem first_time (hI : I.marked) (hg : stubGeometry X) (hst : I.stub = orderedPrefix X σ) (h1 : singleTip X σ) (l : Lifted I false X t₁ t₂ β) :
    t₁ = (coordinateRay X).capTime X σ := by
  have h2 : t₁ ∈ X.times (pt ((coordinateRay X).η σ)) := by
    refine ⟨⟨l.times.1, l.times.2.1.trans l.times.2.2⟩, (start_run hI l).1.trans ?_⟩
    show I.stub.finish = _
    rw [hst]; exact N27_1.PrefixState.finish_prefixTo hg.2.1 σ
  rw [show X.times _ = _ from h1] at h2
  exact h2

theorem times_first (hI : I.marked) (hg : stubGeometry X) (hη : ∀ t, (coordinateRay X).η t = Complex.exp (a.pos (o t)))
    (cl : Clock a.pos X ((coordinateRay X).capTime X ∘ o.symm)) (hst : I.stub = orderedPrefix X σ) (h1 : singleTip X σ) (l : Lifted I false X t₁ t₂ β)
    {y : ℝ} (hy : pt (Complex.exp (a.pos y)) ∈ I.region) : ((coordinateRay X).capTime X ∘ o.symm) y ∈ Ioo t₁ t₂ := by
  refine ⟨?_, ?_⟩
  · by_contra hn
    rw [first_time hI hg hst h1 l] at hn
    have h2 : o.symm y ≤ σ := hg.2.2.2.1.le_iff_le.1 (not_lt.1 hn)
    refine hy.2 (trace_fill I ?_)
    rw [(fill_ex hg hη hst).2]
    exact mem_image_of_mem _ (mem_insert_of_mem _ ⟨y, (o.symm_apply_le).1 h2, rfl⟩)
  · by_contra hn
    refine after_exit l ⟨not_lt.1 hn, (cl.mem y).2.le⟩ ?_
    rw [cl.run]; exact hy.1

/-- In every interval of its time the lift is in the open strip. -/
theorem free_of (hm : I.stubMark) (l : Lifted I s X t₁ t₂ β) (h12 : t₁ < t₂)
    (h : ∀ v w : ℝ, t₁ ≤ v → v < w → w ≤ t₂ → ∃ r ∈ Ioo v w, X.run r ∉ I.stub.trace) {p q : ℝ} (h0 : 0 ≤ p) (hpq : p < q) (h1 : q ≤ 1) :
    ∃ u ∈ Ioo p q, β u ∈ I.openStrip := by
  have hd : 0 < t₂ - t₁ := sub_pos.2 h12
  obtain ⟨r, hr, hn⟩ := h (t₁ + (t₂ - t₁) * p) (t₁ + (t₂ - t₁) * q) (by nlinarith) (by nlinarith) (by nlinarith)
  have e : t₁ + (t₂ - t₁) * ((r - t₁) / (t₂ - t₁)) = r := by field_simp; ring
  have hu : (r - t₁) / (t₂ - t₁) ∈ Ioo p q := by
    constructor
    · rw [lt_div_iff₀ hd]; nlinarith [hr.1]
    · rw [div_lt_iff₀ hd]; nlinarith [hr.2]
  have h01 : (r - t₁) / (t₂ - t₁) ∈ Icc (0:ℝ) 1 := ⟨h0.trans hu.1.le, hu.2.le.trans h1⟩
  have h2 := l.closed _ h01
  refine ⟨_, hu, lt_of_le_of_ne h2.1 fun h3 => hn ?_, lt_of_le_of_ne h2.2 (l.before _ ⟨h01.1, hu.2.trans_le h1⟩)⟩
  have h4 := l.reads _ h01
  rw [e] at h4
  rw [← h4]; exact edge_trace hm h3.symm

theorem free_first (hI : I.marked) (hg : stubGeometry X) (hst : I.stub = orderedPrefix X σ) (h1 : singleTip X σ) (l : Lifted I false X t₁ t₂ β) :
    ∀ v w : ℝ, t₁ ≤ v → v < w → w ≤ t₂ → ∃ r ∈ Ioo v w, X.run r ∉ I.stub.trace := fun v w hv hvw hw => by
  rw [first_time hI hg hst h1 l] at hv
  obtain ⟨r, hr, h2⟩ := N78_FreeTimes.free_dense hg σ hv hvw (hw.trans l.times.2.2)
  exact ⟨r, hr, by rw [hst]; exact connectedComponentIn_subset _ _ h2⟩

/-! ### The second path -/

theorem free_second {T : ℝ → ℝ} {S : ℝ} (hM : Mid a.pos b.pos) (cl : Clock b.pos X T) (htr : I.stub.trace = pt '' seg (Complex.exp ∘ a.pos) S)
    (h01 : 0 ≤ t₁ ∧ t₂ ≤ 1) : ∀ v w : ℝ, t₁ ≤ v → v < w → w ≤ t₂ → ∃ r ∈ Ioo v w, X.run r ∉ I.stub.trace := fun v w hv hvw hw => by
  obtain ⟨v', h1, h2⟩ := exists_between hvw
  obtain ⟨w', h3, h4⟩ := exists_between h2
  obtain ⟨y, hy⟩ := cl.surj v' ⟨(h01.1.trans hv).trans_lt h1, h2.trans_le (hw.trans h01.2)⟩
  obtain ⟨z, hz⟩ := cl.surj w' ⟨((h01.1.trans hv).trans_lt h1).trans h3, h4.trans_le (hw.trans h01.2)⟩
  obtain ⟨u, hu, hug⟩ := hM.dense (cl.mono.lt_iff_lt.1 (by rw [hy, hz]; exact h3) : y < z)
  refine ⟨T u, ⟨h1.trans (hy ▸ cl.mono hu.1), (hz ▸ cl.mono hu.2 : T u < w').trans h4⟩, ?_⟩
  rw [cl.run, htr]
  rintro ⟨w, hw, e⟩
  exact Mid.gap_off hM.cf hug S (OnePoint.coe_injective e ▸ hw)

/-- **Before its start the second path is in the fill.** -/
theorem times_second {A : Curve} {T : ℝ → ℝ} (hA : A ∈ properCurves) (hX : X ∈ properCurves) (hg : stubGeometry A)
    (hη : ∀ t, (coordinateRay A).η t = Complex.exp (a.pos (o t))) (cA : Clock a.pos A ((coordinateRay A).capTime A ∘ o.symm)) (cl : Clock b.pos X T)
    (hM : Mid a.pos b.pos) (hst : I.stub = orderedPrefix A σ) (hs : I.separated) (hm : I.stubMark) (l : Lifted I true X t₁ t₂ β)
    {y : ℝ} (hy : pt (Complex.exp (b.pos y)) ∈ I.region) : T y ∈ Ioo t₁ t₂ := by
  refine ⟨?_, ?_⟩
  · by_contra hn
    have hn := not_lt.1 hn
    -- the start is not the origin
    have hP : startPt I true ≠ pt 0 := fun e => by
      have h1 : t₁ ≤ 0 := by
        rw [l.first]
        exact N4_1.firstTime_le ⟨le_rfl, zero_le_one⟩ (by rw [e]; exact hX.1)
      linarith [(cl.mem y).1]
    obtain ⟨m₁, m₂, ⟨-, -, -, h1⟩, ⟨-, -, -, h2⟩, h3⟩ := hm
    obtain ⟨p1, q1⟩ := h1 I.force ⟨by linarith [hs.1], le_rfl⟩
    obtain ⟨p2, q2⟩ := h2 I.force ⟨le_rfl, by linarith [hs.2]⟩
    set κ := (coordinateRay A).capTime A σ with hκ
    have hκ1 := N77_5RayMeas.capTime_mem hg σ
    have hrun : ∀ r ∈ Icc (0:ℝ) 1, I.stub.run r = A.run (κ * r) := fun r hr => by
      rw [hst, ← QConst.part_cap hA hg σ]; exact N11_2FinSta.run_part (Ioo_subset_Icc_self hκ1) hr
    have hne : ∀ r ∈ Icc (0:ℝ) 1, startPt I true = I.stub.run r → 0 < r := fun r hr e => by
      refine lt_of_le_of_ne hr.1 fun h => hP ?_
      rw [e, ← h, hrun 0 ⟨le_rfl, zero_le_one⟩, mul_zero]; exact hA.1
    have r1 := hne _ p1 q1
    have r2 := hne _ p2 q2
    have h4 : m₁ I.force ≠ m₂ I.force := h3.resolve_right fun h => r1.ne' h.1
    have tm : ∀ r ∈ Icc (0:ℝ) 1, 0 < r → startPt I true = I.stub.run r → ∃ z ≤ o σ, ((coordinateRay A).capTime A ∘ o.symm) z = κ * r ∧
        pt (Complex.exp (a.pos z)) = startPt I true := fun r hr h0 e => by
      obtain ⟨z, hz⟩ := cA.surj (κ * r) ⟨mul_pos hκ1.1 h0, by nlinarith [hκ1.1, hκ1.2, hr.2]⟩
      refine ⟨z, cA.mono.le_iff_le.1 ?_, hz, by rw [← cA.run, hz, e, hrun r hr]⟩
      rw [hz]
      simp only [Function.comp, OrderIso.symm_apply_apply]
      nlinarith [hκ1.1, hr.2]
    obtain ⟨z1, a1, b1, c1⟩ := tm _ p1 r1 q1
    obtain ⟨z2, a2, b2, c2⟩ := tm _ p2 r2 q2
    have hz : z1 ≠ z2 := fun e => h4 (by
      rw [e, b2] at b1
      exact (mul_left_cancel₀ hκ1.1.ne' b1).symm)
    obtain ⟨u1, u2, d1, d2, d3, d4⟩ := exists_contact hM.cf hz (OnePoint.coe_injective (c1.trans c2.symm))
    obtain ⟨x₀, hx⟩ := hM.contact d3
    have h5 : t₁ ≤ T x₀ := by
      rw [l.first]
      refine N4_1.firstTime_le (Ioo_subset_Icc_self (cl.mem x₀)) ?_
      show X.run (T x₀) = startPt I true
      rw [cl.run, hx, d4, c2]
    refine before_contact hM hx (hx.trans d3) (d1.trans (max_le a1 a2)) (d2.trans (max_le a1 a2)) (cl.mono.le_iff_le.1 (hn.trans h5)) ?_
    rw [← (fill_ex hg hη hst).1]; exact hy.2
  · by_contra hn
    refine after_exit l ⟨not_lt.1 hn, (cl.mem y).2.le⟩ ?_
    rw [cl.run]; exact hy.1

end IGBlueprint.Lib.N78_OlfFin
