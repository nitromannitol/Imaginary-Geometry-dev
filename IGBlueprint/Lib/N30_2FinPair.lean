import IGBlueprint.Lib.N30_2FinFine
import IGBlueprint.Lib.N30_1SurveyUnion
import IGBlueprint.Lib.N30_1Subparts

/-!
# Node 30.2: two good samples with the same record: the banks

`cut_basic`: the cut set of a good sample is a compact thin continuum union. `cutSet_eq`: it is read from the record.
`ore_seen`: the part of a request before an earlier time. `gap`: the difference of the two one-ray means is constant.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2Fin

open IGBlueprint N25_1Fin N22_1Fin N30_2Rec

variable {n m : ℕ} {d : Survey n} {f : Fin n → ℚ → ℕ → Reports n → Fld d.b.U}

section One

variable {μ : Fin n → ℚ → ℕ → Fld d.b.U} {γ : Fin n → Ray} {s : Schedule n m} {M : Fld d.b.U}

/-- The positive requests as a schedule. -/
theorem exists_cuts (s : Schedule n m) (hs : Schedule.noFull s) : ∃ (l : ℕ) (e : Fin l → Fin m),
    (∀ a, ∃ t, (s (e a)).atCut = .cut t) ∧ ∀ (γ : Fin n → Ray), cutSet d γ s = ⋃ a, (s (e a)).seen d.b.U d.z γ := by
  classical
  let I := {j // (s j).atCut ≠ .seed}
  let E := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun a => (E a).1, fun a => ?_, fun γ => ?_⟩
  · have h1 := (E a).2
    have h2 := hs (E a).1
    cases h : (s (E a).1).atCut with
    | seed => exact absurd h h1
    | cut t => exact ⟨t, rfl⟩
    | full => exact absurd h h2
  · exact (E.surjective.iUnion_comp fun j : I => (s j).seen d.b.U d.z γ).symm

theorem Fine.sub (F : Fine d f μ γ s M) {l : ℕ} (e : Fin l → Fin m) :
    d.cutsFit γ (s ∘ e) ∧ Schedule.noFull (s ∘ e) := ⟨fun a => F.fits (e a), fun a => F.full (e a)⟩

theorem Fine.cut_basic (F : Fine d f μ γ s M) : IsCompact (cutSet d γ s) ∧ cutSet d γ s ⊆ points d.b.U ∧
    dimH (cutSet d γ s) < ENNReal.ofReal (7/4 : ℝ) ∧ (cutSet d γ s).Nonempty := by
  obtain ⟨l, e, -, he⟩ := exists_cuts (d := d) s F.full
  obtain ⟨h1, h2⟩ := F.sub e
  obtain ⟨h3, h4, -, h5, -⟩ := F.thin l (s ∘ e) h1 h2
  rw [he γ]
  refine ⟨h3, h4, h5, ?_⟩
  obtain ⟨j, hj⟩ := F.pos
  rw [← he γ]
  exact ⟨_, mem_iUnion.2 ⟨⟨j, hj⟩, ((F.thin m s F.fits F.full).2.2.2.2 j hj).2.1⟩⟩

theorem Fine.seen_closed (F : Fine d f μ γ s M) (j : Fin m) : IsClosed ((s j).seen d.b.U d.z γ) := by
  obtain ⟨h1, h2⟩ := F.sub (fun _ : Fin 1 => j)
  have h3 := (F.thin 1 _ h1 h2).1
  have e : ⋃ i : Fin 1, ((s ∘ fun _ => j) i).seen d.b.U d.z γ = (s j).seen d.b.U d.z γ :=
    iUnion_const (ι := Fin 1) ((s j).seen d.b.U d.z γ)
  simp only [e] at h3
  exact h3.isClosed

theorem Fine.outside (F : Fine d f μ γ s M) :
    points (Schedule.outside d.b.U d.z γ s) = points d.b.U \ ⋃ j, (s j).seen d.b.U d.z γ := by
  rw [points_outside, (F.thin m s F.fits F.full).1.isClosed.closure_eq]

theorem Fine.geo (F : Fine d f μ γ s M) (i : Fin n) (k : ℕ) :
    (γ i k).geometricTo (Ray.endTime (around d.b.U (d.z i)) (γ i) k) := ((F.rg i).adm k).2.1.1

/-- The trace of a cut ray. -/
theorem Fine.front (F : Fine d f μ γ s M) (i : Fin n) {t : ℝ} (ht : Ray.live (around d.b.U (d.z i)) (γ i) t) :
    (RayCut.cut t).pointsSeen d.b.U (d.z i) (γ i) =
      insert (d.z i) ((fun v => (Ray.atClock (around d.b.U (d.z i)) (γ i) v).η v + d.z i) '' Iic t) := by
  have hV : ∀ k, points (exhauster (around d.b.U (d.z i)) k) ⊆ points (exhauster (around d.b.U (d.z i)) (k+1)) :=
    fun k => subset_closure.trans ((F.rg i).ex.1 k).2.2
  refine (N30_1RayPrefix.finiteTrace_prefixTo_map (N30_1SelectedCut.atClock_geometricTo ht (F.geo i)) (d.z i)).trans ?_
  refine congrArg _ (image_congr fun v hv => ?_)
  exact congrArg (· + d.z i) (N30_1ClockConsistency.atClock_past_eq hV (F.rg i).cons (mem_Iic.1 hv) ht)

theorem live_of_le {i : Fin n} {q t : ℝ} (hq : q ≤ t)
    (ht : Ray.live (around d.b.U (d.z i)) (γ i) t) : Ray.live (around d.b.U (d.z i)) (γ i) q :=
  ht.imp fun _ h => hq.trans h

/-- The request before the cut. -/
theorem ore_eq {i : Fin n} {q : ℚ} {k : ℕ} (hk : (q:ℝ) ≤ Ray.endTime (around d.b.U (d.z i)) (γ i) k) :
    ore d i q k γ = fun _ => ⟨i, .cut q, true⟩ := by
  funext _
  simp only [ore, oneCut, stp]
  rw [min_eq_left (show (q:ℝ) ≤ (γ i k).exitTime _ from hk)]

theorem ore_outside {i : Fin n} {q : ℚ} {k : ℕ} : points (Schedule.outside d.b.U d.z γ (ore d i q k γ)) =
    points d.b.U \ closure ((ore d i q k γ 0).seen d.b.U d.z γ) := by
  rw [points_outside]
  congr 2
  ext w; simp [mem_iUnion, Fin.exists_fin_one]

/-- **The middle of a bank lies in the request before a rational time.** -/
theorem Fine.arc (F : Fine d f μ γ s M) {j : Fin m} {T : ℝ} (hT : (s j).atCut = .cut T) {A : ℂ ≃ₜ ℂ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hA : A '' (Complex.ofReal '' Ioo (-1) 1) = pt ⁻¹' ((d.arc γ (s j)).part a b).openTrace) :
    ∃ q : ℚ, (q:ℝ) < T ∧ A '' (Complex.ofReal '' Ioo (-(1/2)) (1/2)) ⊆
      (RayCut.cut q).pointsSeen d.b.U (d.z (s j).label) (γ (s j).label) := by
  have hl : Ray.live (around d.b.U (d.z (s j).label)) (γ (s j).label) T := by
    have := F.fits j; simp only [hT] at this; exact this
  have hgeo := N30_1SelectedCut.atClock_geometricTo hl (F.geo _)
  have hc : d.arc γ (s j) = ((Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).prefixTo T).map
      (translate (d.z (s j).label)) := by
    unfold Survey.arc; rw [hT]; rfl
  rw [hc] at hA
  have hfin : (((Ray.atClock (around d.b.U (d.z (s j).label)) (γ (s j).label) T).prefixTo T).map
      (translate (d.z (s j).label)) |>.part a b).openTrace ⊆ pt '' univ :=
    (image_mono Ioo_subset_Icc_self).trans ((N30_1Subparts.trace_part_subset ha hab.le hb).trans
      (N30_1SurveyGeometry.trace_is_finite hgeo _))
  obtain ⟨τ, hτ, h1⟩ := arc_early hgeo (d.z (s j).label) ha hab hb hA hfin
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hτ
  refine ⟨q, hq2, h1.trans ?_⟩
  rw [F.front _ (live_of_le hq2.le hl)]
  refine insert_subset_insert ?_
  rintro _ ⟨v, hv, rfl⟩
  have hV : ∀ k, points (exhauster (around d.b.U (d.z (s j).label)) k) ⊆
      points (exhauster (around d.b.U (d.z (s j).label)) (k+1)) :=
    fun k => subset_closure.trans ((F.rg _).ex.1 k).2.2
  exact ⟨v, mem_Iic.2 ((mem_Iic.1 hv).trans hq1.le),
    congrArg (· + d.z _) (N30_1ClockConsistency.atClock_past_eq hV (F.rg _).cons ((mem_Iic.1 hv).trans hτ.le) hl).symm⟩

end One

section Two

variable {μ μ' : Fin n → ℚ → ℕ → Fld d.b.U} {γ γ' : Fin n → Ray} {s s' : Schedule n m} {M M' : Fld d.b.U}

/-- Two good samples with the same record see the same sets. -/
theorem seen_eq_of (F : Fine d f μ γ s M) (F' : Fine d f μ' γ' s' M')
    (hR : Schedule.record d.b.U d.z γ s .all = Schedule.record d.b.U d.z γ' s' .all) (j : Fin m) :
    (s j).seen d.b.U d.z γ = (s' j).seen d.b.U d.z γ' := by
  have h := seen_eq F.rg F'.rg (F.fits j) (F'.fits j) (rep_eq hR j)
  rwa [(F.seen_closed j).closure_eq, (F'.seen_closed j).closure_eq] at h

theorem cutSet_eq (F : Fine d f μ γ s M) (F' : Fine d f μ' γ' s' M')
    (hR : Schedule.record d.b.U d.z γ s .all = Schedule.record d.b.U d.z γ' s' .all) :
    cutSet d γ s = cutSet d γ' s' := by
  have h : ∀ j, (s j).atCut = (s' j).atCut := fun j => atCut_eq (rep_eq hR j)
  ext w
  simp only [cutSet, mem_iUnion, Subtype.exists, h, seen_eq_of F F' hR]

theorem outside_eq_of (F : Fine d f μ γ s M) (F' : Fine d f μ' γ' s' M')
    (hR : Schedule.record d.b.U d.z γ s .all = Schedule.record d.b.U d.z γ' s' .all) :
    points (Schedule.outside d.b.U d.z γ s) = points (Schedule.outside d.b.U d.z γ' s') := by
  rw [F.outside, F'.outside]
  simp only [seen_eq_of F F' hR]

/-- The reference integer. -/
def ref (d : Survey n) (γ : Fin n → Ray) (s : Schedule n m) : ℤ := Request.origin d.b.U d.z γ (List.ofFn s)

theorem turnMean_top (hU : d.b.U = ⊤) (K : Set ℂ) (g : ℂ → ℝ) : turnMean d.b.U K g = regular d.b.U fun _ => 1 := by
  simp only [turnMean, hU, ite_true]

/-- **The means of the two rays differ by a constant.** -/
theorem gap (F : Fine d f μ γ s M) (F' : Fine d f μ' γ' s' M')
    (hR : Schedule.record d.b.U d.z γ s .all = Schedule.record d.b.U d.z γ' s' .all) {j : Fin m} {T : ℝ}
    (hT : (s j).atCut = .cut T) {q : ℚ} (hq : (q:ℝ) ≤ T) {k : ℕ}
    (hk : (q:ℝ) ≤ Ray.endTime (around d.b.U (d.z (s j).label)) (γ (s j).label) k)
    (hk' : (q:ℝ) ≤ Ray.endTime (around d.b.U (d.z (s j).label)) (γ' (s j).label) k) :
    (ore d (s j).label q k γ 0).seen d.b.U d.z γ = (ore d (s j).label q k γ' 0).seen d.b.U d.z γ' ∧
    shift M (-(ref d γ s : ℝ) * d.p.r) - shift M' (-(ref d γ' s' : ℝ) * d.p.r) =
      (M - μ (s j).label q k) - (M' - μ' (s j).label q k) := by
  have hlab : (s j).label = (s' j).label := label_eq (rep_eq hR j)
  have hT' : (s' j).atCut = .cut T := (atCut_eq (rep_eq hR j)).symm.trans hT
  have hl : Ray.live (around d.b.U (d.z (s j).label)) (γ (s j).label) T := by
    have := F.fits j; simp only [hT] at this; exact this
  have hl' : Ray.live (around d.b.U (d.z (s j).label)) (γ' (s j).label) T := by
    have := F'.fits j; simp only [hT', ← hlab] at this; exact this
  have hlq := live_of_le hq hl
  have hlq' := live_of_le hq hl'
  have h1 := cut_eq (b := true) hq hT (rep_eq hR j)
  rw [← hlab] at h1
  obtain ⟨hZ, hidx⟩ := one_eq (W := exhauster (around d.b.U (d.z (s j).label)) k) (k := k) F.rg F'.rg rfl hq hT
    (rep_eq hR j) hk hk'
  have hseen : (ore d (s j).label q k γ 0).seen d.b.U d.z γ = (ore d (s j).label q k γ' 0).seen d.b.U d.z γ' := by
    rw [ore_eq hk, ore_eq hk']
    have h2 := seen_eq (r₁ := ⟨(s j).label, .cut q, true⟩) (r₂ := ⟨(s j).label, .cut q, true⟩) F.rg F'.rg hlq hlq' h1
    have c1 := (F.thin 1 (fun _ => ⟨(s j).label, .cut q, true⟩) (fun _ => hlq) (fun _ => by simp)).1
    have c2 := (F'.thin 1 (fun _ => ⟨(s j).label, .cut q, true⟩) (fun _ => hlq') (fun _ => by simp)).1
    simp only [iUnion_const] at c1 c2
    rwa [c1.isClosed.closure_eq, c2.isClosed.closure_eq] at h2
  refine ⟨hseen, ?_⟩
  set i := (s j).label with hi
  have hout : Schedule.outside d.b.U d.z γ (ore d i q k γ) = Schedule.outside d.b.U d.z γ' (ore d i q k γ') := by
    apply TopologicalSpace.Opens.ext
    show points _ = points _
    rw [ore_outside, ore_outside, hseen]
  have hZ' : Schedule.record d.b.U d.z γ (ore d i q k γ) .geometric =
      Schedule.record d.b.U d.z γ' (ore d i q k γ') .geometric := hZ
  have hix : (ore d i q k γ 0).index d.b.U d.z γ - ref d γ s = (ore d i q k γ' 0).index d.b.U d.z γ' - ref d γ' s' := hidx
  by_cases hU : d.b.U = ⊤
  · have e1 := F.form i q k (fun _ => 0) (fun h => absurd hU h)
    have e2 := F'.form i q k (fun _ => 0) (fun h => absurd hU h)
    rw [turnMean_top hU, hZ'] at e1
    rw [turnMean_top hU] at e2
    have hix' : ((ore d i q k γ 0).index d.b.U d.z γ : ℝ) - ref d γ s =
        ((ore d i q k γ' 0).index d.b.U d.z γ' : ℝ) - ref d γ' s' := by exact_mod_cast hix
    ext φ
    have r1 : ∀ c : ℝ, regular d.b.U (fun _ => c) φ = c * mass φ := fun c => N21_2Fin.regular_const c φ
    have a1 : μ i q k φ = f i q k (Schedule.record d.b.U d.z γ' (ore d i q k γ') .geometric) φ +
        (((ore d i q k γ 0).index d.b.U d.z γ : ℝ) * d.p.r) * regular d.b.U (fun _ => (1:ℝ)) φ := by rw [e1]; rfl
    have a2 : μ' i q k φ = f i q k (Schedule.record d.b.U d.z γ' (ore d i q k γ') .geometric) φ +
        (((ore d i q k γ' 0).index d.b.U d.z γ' : ℝ) * d.p.r) * regular d.b.U (fun _ => (1:ℝ)) φ := by rw [e2]; rfl
    show (M φ + regular d.b.U (fun _ => -(ref d γ s : ℝ) * d.p.r) φ) -
      (M' φ + regular d.b.U (fun _ => -(ref d γ' s' : ℝ) * d.p.r) φ) = (M φ - μ i q k φ) - (M' φ - μ' i q k φ)
    rw [a1, a2, r1, r1, r1]
    linear_combination (d.p.r * mass φ) * hix'
  · have o1 : ref d γ s = 0 := by simp only [ref, Request.origin, hU, ite_false]
    have o2 : ref d γ' s' = 0 := by simp only [ref, Request.origin, hU, ite_false]
    rw [o1, o2, sub_zero, sub_zero] at hix
    have hcpt : IsCompact (d.b.wall (Schedule.outside d.b.U d.z γ (ore d i q k γ))) ∧
        d.b.wall (Schedule.outside d.b.U d.z γ (ore d i q k γ)) ⊆ points d.b.U := by
      have c1 := F.thin 1 (ore d i q k γ) (fun _ => by rw [ore_eq hk]; exact hlq) (fun _ => by rw [ore_eq hk]; simp)
      have e : ⋃ a, (ore d i q k γ a).seen d.b.U d.z γ = (ore d i q k γ 0).seen d.b.U d.z γ := by
        ext w; simp [mem_iUnion, Fin.exists_fin_one]
      simp only [e] at c1
      have e3 : d.b.wall (Schedule.outside d.b.U d.z γ (ore d i q k γ)) = (ore d i q k γ 0).seen d.b.U d.z γ := by
        show points d.b.U \ points _ = _
        rw [ore_outside, c1.1.isClosed.closure_eq, Set.sdiff_sdiff_right_self]
        exact inter_eq_right.2 c1.2.1
      rw [e3]
      exact ⟨c1.1, c1.2.1⟩
    obtain ⟨g, hg⟩ := N26_1Fin.exists_plateau hcpt.1 hcpt.2
    have e1 := F.form i q k g (fun _ => hg)
    have e2 := F'.form i q k g (fun _ => hout ▸ hg)
    have h3 : μ i q k = μ' i q k := by rw [e1, e2, hZ', hout, hix]
    rw [o1, o2, h3, N30_2Ker.shift_sub_shift]
    abel

end Two

end IGBlueprint.Lib.N30_2Fin
