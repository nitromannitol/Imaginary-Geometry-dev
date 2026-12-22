import IGBlueprint.Lib.N40_2RepPairB
import IGBlueprint.Lib.N40_2RepLocB
import IGBlueprint.Lib.N40_2RepStaD
import IGBlueprint.Lib.N40_2RepMst

/-!
# Node 40.2, repaired form: the start of a run, and the runs of a field and of its slide

`start_inv`: at the start the pair at the time `-n` describes the origin ray. `start_same`: the pair at the start of the
slid field is the twin of the pair at the start. `run_slide`: the run of the slid field shows at the exit from `V` the same
data as the run of the field, if the slide is away from `V`. `run_good`: every run is described by a pair at its end.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor LQGMetric LQGMetric.MarkovZB
open IGBlueprint.Lib.N29_1 (cutExteriorField cutCorrection)
open IGBlueprint.Lib.N22_1Fin (SamePast Leaves slide)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {θ K : ℝ} {f : ℂ → ℝ} {Θ : St → DiskField} {m : ℤ} {V : Window}

/-- The pair at the start. -/
def startP (p : Seed) (θ : ℝ) (n : ℕ) (h : WPField p.r) : St × DiskField := (startS p θ n h, startB p θ n h)

theorem ray_eq {a b : PlaneRay} (h : crd a = crd b) : a = b := by
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
  simp only [crd, Prod.mk.injEq] at h
  simp [h.1, h.2.1, h.2.2]

/-- **At the start the pair at the time `-n` describes the origin ray.** -/
theorem start_inv (hp : p.sector K) (hθ : θ ∈ strictAngles) (hF : Choice p F) :
    ∀ᵐ x ∂wpField p.r, ∀ n : ℕ, Inv F p x.rep [(p.ρ, 1)] 0 θ (HeldRay.start p x.rep θ) (startP p θ n x) := by
  refine ae_all_iff.2 fun n => ?_
  have hs := stage_one (p := p) hθ
  have h1 := startPart K p θ F n hp hθ hF
  have h2 := h1.1 _ ((nul_from hs hp hF).union ((exists_fillset p).choose_spec.1 _ _))
  filter_upwards [h1.2, h2, ae_filled hp.2.2.1 (sector_q_lt hp) θ (-(n : ℝ))] with x ⟨hh, he, hm⟩ hx ⟨_, g, hg, hf⟩
  have hB : startB p θ n x = g := inDisk_eq (e := originRay p θ x.rep) hg hf
  refine ⟨hh, Ok.of_not (B := badF F _ 0 ∪ fillN p) subset_rfl hx hh.shp, ray_eq he, ?_, rfl, rfl, rfl, fun u => (hm u).symm⟩
  show cutExteriorField p (originRay p θ x.rep) (-(n : ℝ)) _ = restrictField punctured (startB p θ n x)
  rw [hB]; exact hf

theorem start_marks (hp : p.sector K) (hθ : θ ∈ strictAngles) {x : WPField p.r}
    (h : ∀ n : ℕ, Inv F p x.rep [(p.ρ, 1)] 0 θ (HeldRay.start p x.rep θ) (startP p θ n x)) :
    MarksOk p (HeldRay.start p x.rep θ) := fun t => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-t)
  exact (h n).marks_ok (stage_one hθ) hp (show -(n : ℝ) ≤ t by linarith)

/-- **The pair at the start of the slid field is the twin.** -/
theorem start_same (hA : Apart f V) (hΘ : Lifts f Θ) {x x' : WPField p.r}
    (h : ∀ n : ℕ, Inv F p x.rep [(p.ρ, 1)] 0 θ (HeldRay.start p x.rep θ) (startP p θ n x))
    (h' : ∀ n : ℕ, Inv F p x'.rep [(p.ρ, 1)] 0 θ (HeldRay.start p x'.rep θ) (startP p θ n x'))
    (hx' : x'.rep = sld p m f x.rep)
    (hs : SamePast (originRay p θ x'.rep) ((originRay p θ x.rep).addIndex (-m)) ((originRay p θ x.rep).exitTime V))
    {n : ℕ} (hn : -(n : ℝ) ≤ (originRay p θ x.rep).exitTime V) :
    Same F p x.rep f Θ V m [(p.ρ, 1)] 0 θ (HeldRay.start p x.rep θ) (HeldRay.start p x'.rep θ) (startP p θ n x) := by
  set e := originRay p θ x.rep with he
  set e' := originRay p θ x'.rep with he'
  have hU : ∀ t ≤ e.exitTime V, e'.U t = e.U t - 2 * π * m := fun t ht => by
    rw [hs.U (mem_Iic.2 ht)]
    show e.U t + ((-m : ℤ) : ℝ) * fullTurn = _
    unfold fullTurn; push_cast; ring
  have hX : ∀ t ≤ e.exitTime V, e'.X t = e.X t := fun t ht => hs.X (mem_Iic.2 ht)
  have hw : ∀ t ≤ e.exitTime V, e'.lifted p.ρ t = tw (2 * π * m) (e.lifted p.ρ t) := fun t ht => by
    show CircleWord.reciprocal (-e'.U t) (-(e'.U t + e'.X t)) p.ρ =
      tw _ (CircleWord.reciprocal (-e.U t) (-(e.U t + e.X t)) p.ρ)
    rw [tw_reciprocal, hU t ht, hX t ht]
    congr 1 <;> ring
  have i1 := h n
  have hl : Leaves V e := i1.leaves hA.zero hA.cV
  have hd : Disjoint (tsupport f) (e.trace (-(n : ℝ))) :=
    hA.dis.mono_right ((insert_subset_insert (image_mono (Iic_subset_Iic.2 hn))).trans
      (trace_exit i1.held.gen hl hA.zero))
  have hlift := hΘ _ _ _ _ i1.held
  have hS : startS p θ n x' = twS m (startS p θ n x) := by
    refine Prod.ext (funext fun t => hU _ ((min_le_left _ _).trans hn)) (Prod.ext (funext fun t =>
      hX _ ((min_le_left _ _).trans hn)) (Prod.ext rfl (Prod.ext rfl (hw _ hn))))
  have hB : startB p θ n x' = (tau p m Θ (startP p θ n x)).2 := by
    have h1 := twin_cut (m := m) i1.held hlift i1.fld hA.smooth.continuous hA.cpt (hs.mono hn)
    rw [← sld_shift, ← hx'] at h1
    exact inDisk_eq (fills_twin i1.held hlift i1.ok.fil hA.smooth hA.cpt hd) h1
  have hP : startP p θ n x' = tau p m Θ (startP p θ n x) := Prod.ext hS hB
  refine ⟨i1, ?_, hn, fun r hr => hw r (hr.trans hn)⟩
  have h2 := h' n
  rw [hP] at h2
  rw [hx'] at h2 ⊢
  exact h2

/-! ### Whole runs -/

/-- The changes of a valid plan. -/
theorem exists_changes {u : StrictPlan} (hu : u.valid) : ∃ L : List Chg, L.map Subtype.val = u.changes :=
  ⟨u.changes.attach.map fun i => ⟨i.1, hu.2 i.1 i.2⟩, by
    rw [List.map_map]; exact List.attach_map_subtype_val _⟩

theorem runF_eq {u : StrictPlan} {L : List Chg} (hL : L.map Subtype.val = u.changes) (g : PlaneField) :
    runF F u p g = runL F p g L (HeldRay.start p g u.first) := by
  unfold runF runL; rw [hL]

/-- An early time for the start. -/
theorem exists_early (L : List Chg) (c : HeldRay) (T : ℝ) : ∃ n : ℕ, -(n : ℝ) ≤ T ∧
    ∀ i ∈ L.head?, ∀ t, i.1.1 c.stages c.e = some t → -(n : ℝ) < t := by
  obtain ⟨n, hn⟩ := exists_nat_ge (-T)
  rcases L with _ | ⟨i, L⟩
  · exact ⟨n, by linarith, fun i hi => by simp at hi⟩
  rcases e : i.1.1 c.stages c.e with _ | t
  · refine ⟨n, by linarith, fun k hk t ht => ?_⟩
    obtain rfl : i = k := by simpa using hk
    rw [e] at ht; exact absurd ht (by simp)
  · obtain ⟨k, hk⟩ := exists_nat_gt (-t)
    refine ⟨max n k, ?_, fun k' hk' s hs => ?_⟩
    · have : (n : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_left n k
      linarith
    · obtain rfl : i = k' := by simpa using hk'
      rw [e] at hs
      obtain rfl := Option.some.inj hs
      have : (k : ℝ) ≤ (max n k : ℕ) := by exact_mod_cast le_max_right n k
      linarith

/-- The pairs along the changes of the plan avoid null sets. -/
theorem start_trk (hp : p.sector K) (hθ : θ ∈ strictAngles) (hF : Choice p F)
    {B : List (ℝ × ℤ) → ℕ → Set (St × DiskField)} (hB : ∀ S j θ, Stage p S j θ → Nul p S j (B S j)) (L : List Chg) :
    ∀ᵐ x ∂wpField p.r, ∀ n : ℕ, Trk F p B L [(p.ρ, 1)] 0 θ (startP p θ n x) := by
  obtain ⟨N, hN, h1⟩ := nul_trk hF hp hB L _ _ _ (stage_one hθ)
  exact ae_all_iff.2 fun n => ((startPart K p θ F n hp hθ hF).1 N hN).mono fun x hx => h1 _ hx

/-- The null sets for the run of one field. -/
theorem nul_ok (hp : p.sector K) (hF : Choice p F) : ∀ S j θ, Stage p S j θ → Nul p S j (badF F S j ∪ fillN p) :=
  fun _ _ _ hs => (nul_from hs hp hF).union ((exists_fillset p).choose_spec.1 _ _)

/-- **Every run is described by a pair at its end.** -/
theorem run_good (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, MarksOk p (runF F u p x.rep) ∧
      ∃ S j θ y, Stage p S j θ ∧ Inv F p x.rep S j θ (runF F u p x.rep) y := by
  obtain ⟨L, hL⟩ := exists_changes hu
  filter_upwards [start_inv hp hu.1 hF, start_trk hp hu.1 hF (nul_ok hp hF) L] with x h1 h2
  obtain ⟨n, -, hn⟩ := exists_early L (HeldRay.start p x.rep u.first) 0
  obtain ⟨S, j, θ, y, k1, k2, k3⟩ := run_inv hp (fun _ _ => subset_rfl) L _ _ _ _ _ (stage_one hu.1) (h1 n)
    (start_marks hp hu.1 h1) rfl (h2 n) hn
  rw [runF_eq hL]
  exact ⟨k3, S, j, θ, y, k1, k2⟩

/-- **The run of the slid field.** -/
theorem run_slide (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) (hV : exitWindow V ⊤)
    (f : zsSub ((closure (points V))ᶜ : Set ℂ)) :
    ∀ᵐ x ∂wpField p.r, ∀ m : ℤ, (slide (regular ⊤ f.1) x).rep = sld p m f.1 x.rep →
      Agr m ((runF F u p x.rep).e.exitTime V) (runF F u p x.rep) (runF F u p (slide (regular ⊤ f.1) x).rep) ∧
      Leaves V (runF F u p x.rep).e ∧
      (runF F u p (slide (regular ⊤ f.1) x).rep).atExit V = (runF F u p x.rep).atExit V := by
  have hr : 0 < p.r := N21_3Fin.r_pos hp.2.2.1
  obtain ⟨L, hL⟩ := exists_changes hu
  have hA : Apart f.1 V := ⟨f.2.1, f.2.2.1, hV.1, hV.2.2.1, disjoint_left.2 fun z hz h => f.2.2.2 hz h⟩
  obtain ⟨C, hC⟩ := hA.cpt.exists_bound_of_continuous hA.smooth.continuous
  obtain ⟨Θ, hΘm, hΘ⟩ := exists_theta hA.smooth.continuous hC
  let B : List (ℝ × ℤ) → ℕ → Set (St × DiskField) := fun S j =>
    (badF F S j ∪ fillN p) ∪ ⋃ m : ℤ, loose F p S j (tsupport f.1) m Θ
  have hB : ∀ S j θ, Stage p S j θ → Nul p S j (B S j) := fun S j θ hs =>
    (nul_ok hp hF S j θ hs).union (Nul.iUnion fun m => nul_loose hF hp hs hA.smooth hA.cpt hΘm (fun y e => hΘ S j y e) m)
  have hc (m : ℤ) : Covers F p f.1 Θ m B := ⟨fun _ _ => subset_union_left,
    fun S j => (subset_iUnion (fun m => loose F p S j (tsupport f.1) m Θ) m).trans subset_union_right⟩
  filter_upwards [start_inv hp hu.1 hF, slide_ae hr f (start_inv hp hu.1 hF), start_trk hp hu.1 hF hB L,
    origin_slide hp.2.2.1 (sector_q_lt hp) u.first hV f] with x h1 h2 h3 h4 m hm
  obtain ⟨n, hn, hn'⟩ := exists_early L (HeldRay.start p x.rep u.first) ((originRay p u.first x.rep).exitTime V)
  have h5 := start_same hA hΘ h1 h2 hm (h4 m hm) hn
  have h6 := pair_run hA (hc m) hΘ L _ _ _ _ _ _ (stage_one hu.1) h5 rfl rfl (h3 n) hn'
  rw [runF_eq hL, runF_eq hL]
  rw [← hm] at h6
  exact h6

end IGBlueprint.Lib.N40_2Rep
