import IGBlueprint.Lib.N40_2RepHit
import IGBlueprint.Lib.N42_1FinMList

/-!
# Node 40.2, repaired form: codes for the data at an exit

The data at an exit contain the words as a function of the real time. `RC`: these words are right continuous with a shape
which is constant to the right of each time. So they are read from the rational times: `cd` is a code of the data at an exit
in a standard Borel space, and `uncd` decodes it. `run_rc`: the words of a run are right continuous.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_2Rep
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor
open IGBlueprint.Lib.N21_2Fin (radC radC_of_mem radC_mem)
open IGBlueprint.Lib.N22_1Fin (RayPath rayCode rayDecode rayDecode_rayCode measurable_rayCode measurable_rayDecode)
open IGBlueprint.Lib.N30_2Rec (entry measurable_entry entry_ofFn measurable_ofFn)

variable {F : CircleWord → DiskField → Radial} {p : Seed} {g : PlaneField} {S : List (ℝ × ℤ)} {j : ℕ} {θ K : ℝ}
  {c : HeldRay} {x : St × DiskField} {M : ℝ → CircleWord}

/-! ### Lists -/

section Lists
variable {α : Type} [MeasurableSpace α] [Inhabited α]

/-- A list as its length and its entries. -/
def lc (l : List α) : ℕ × (ℕ → α) := (l.length, entry l)
def ld (z : ℕ × (ℕ → α)) : List α := List.ofFn fun i : Fin z.1 => z.2 i

omit [MeasurableSpace α] in
theorem ld_lc (l : List α) : ld (lc l) = l := by
  refine List.ext_getElem (by simp [ld, lc]) fun i h1 h2 => ?_
  simp [ld, lc, entry]

omit [MeasurableSpace α] [Inhabited α] in
theorem ld_congr {n : ℕ} {v v' : ℕ → α} (h : ∀ i < n, v i = v' i) : ld (n, v) = ld (n, v') := by
  unfold ld
  exact congrArg List.ofFn (funext fun i => h i i.2)

theorem measurable_lc : Measurable (lc : List α → ℕ × (ℕ → α)) :=
  N42_1Fin.measurable_length.prodMk (Measurable.of_eval fun i => measurable_entry i)

theorem measurable_ld : Measurable (ld : ℕ × (ℕ → α) → List α) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact measurable_ofFn (F := fun (v : ℕ → α) (i : Fin n) => v i) fun i => measurable_pi_apply _
end Lists

/-! ### Words at one time -/

/-- The words as they appear in the data at an exit. -/
abbrev WL := ℝ × List (ℝ × ℝ × ℤ)
abbrev WC := ℝ × ℕ × (ℕ → ℝ × ℝ × ℤ)

instance : BorelSpace WC := by
  have h1 : BorelSpace (ℕ × (ℕ → ℝ × ℝ × ℤ)) := inferInstance
  exact Prod.borelSpace

def enc (a : WL) : WC := (a.1, lc a.2)
def dec (z : WC) : WL := (z.1, ld z.2)

theorem dec_enc (a : WL) : dec (enc a) = a := Prod.ext rfl (ld_lc a.2)
theorem measurable_enc : Measurable enc := measurable_fst.prodMk (measurable_lc.comp measurable_snd)
theorem measurable_dec : Measurable dec := measurable_fst.prodMk (measurable_ld.comp measurable_snd)

/-- The word `a` turned by `v`. -/
def sh (v : ℝ) (a : CircleWord) : WL := (a.w + v, a.data.map fun x => (x.1 + v, x.2))

/-- The rational times to the right of `t`. -/
def lq (t : ℝ) : Filter ℚ := comap ((↑) : ℚ → ℝ) (𝓝[>] t)

instance (t : ℝ) : (lq t).IsCountablyGenerated := by unfold lq; infer_instance

instance (t : ℝ) : (lq t).NeBot := by
  refine comap_neBot fun s hs => ?_
  obtain ⟨u, hu, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hs
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (mem_Ioi.1 hu)
  exact ⟨q, hs ⟨h1, h2⟩⟩

/-! ### The code -/

/-- The data at an exit. -/
abbrev Ex := ℝ × PlaneRay × Instructions × (ℝ → WL)
abbrev Cd := ℝ × RayPath × (ℕ × (ℕ → ℝ × ℝ)) × (ℚ → WC)

def cd (A : Ex) : Cd := (A.1, rayCode A.2.1, lc A.2.2.1, fun q => enc (A.2.2.2 q))
def uncd (z : Cd) : Ex := (z.1, rayDecode z.2.1, ld z.2.2.1, fun t => dec (limUnder (lq t) z.2.2.2))

theorem measurable_cd : Measurable cd :=
  measurable_fst.prodMk ((measurable_rayCode.comp measurable_snd.fst).prodMk
    ((measurable_lc.comp measurable_snd.snd.fst).prodMk
      (Measurable.of_eval fun q => measurable_enc.comp ((measurable_pi_apply (q : ℝ)).comp measurable_snd.snd.snd))))

theorem measurable_uncd : Measurable uncd := by
  refine measurable_fst.prodMk ((measurable_rayDecode.comp measurable_snd.fst).prodMk
    ((measurable_ld.comp measurable_snd.snd.fst).prodMk (Measurable.of_eval fun t => measurable_dec.comp ?_)))
  refine (StronglyMeasurable.limUnder (l := lq t) (f := fun (q : ℚ) (z : Cd) => z.2.2.2 q) fun q => ?_).measurable
  exact ((measurable_pi_apply q).comp measurable_snd.snd.snd).stronglyMeasurable

/-- The words of the data are right continuous. -/
def RE (m : ℝ → WL) : Prop := ∀ t, Tendsto (fun r => enc (m r)) (𝓝[>] t) (𝓝 (enc (m t)))

theorem uncd_cd {A : Ex} (h1 : A.2.1 ∈ N22_1Fin.Good) (h2 : RE A.2.2.2) : uncd (cd A) = A := by
  refine Prod.ext rfl (Prod.ext (rayDecode_rayCode h1) (Prod.ext (ld_lc _) (funext fun t => ?_)))
  have h3 : Tendsto (fun q : ℚ => enc (A.2.2.2 q)) (lq t) (𝓝 (enc (A.2.2.2 t))) := (h2 t).comp tendsto_comap
  show dec (limUnder (lq t) fun q : ℚ => enc (A.2.2.2 q)) = _
  rw [h3.limUnder_eq, dec_enc]

/-! ### Right continuous words -/

/-- The words are right continuous, with a shape which does not change to the right of each time. -/
def RC (M : ℝ → CircleWord) : Prop := ∀ t, ∃ S : List (ℝ × ℤ), (∀ᶠ r in 𝓝[≥] t, shape (M r) = S) ∧
  ContinuousWithinAt (fun r => (M r).w) (Ici t) t ∧ ∀ i < S.length, ContinuousWithinAt (fun r => pl (M r) i) (Ici t) t

theorem sh_wd (v w : ℝ) (u : ℕ → ℝ) : enc (sh v (wd S w u)) =
    (w + v, S.length, fun i => if h : i < S.length then (u i + v, S.get ⟨i, h⟩) else default) := by
  refine Prod.ext rfl (Prod.ext (by simp [enc, sh, lc, wd]) (funext fun i => ?_))
  show entry _ i = _
  unfold entry sh wd
  by_cases h : i < S.length
  · simp [h]
  · simp [h]

/-- The turned words, stopped at the time `T`, are right continuous. -/
theorem RC.re (h : RC M) (v T : ℝ) : RE fun t => sh v (M (min t T)) := by
  intro t
  rcases lt_or_ge t T with ht | ht
  swap
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [min_eq_right ht, min_eq_right (ht.trans (le_of_lt hr))]
  obtain ⟨S, h1, h2, h3⟩ := h t
  have hS : shape (M t) = S := h1.self_of_nhdsWithin self_mem_Ici
  have hle : 𝓝[>] t ≤ 𝓝[≥] t := nhdsWithin_mono _ Ioi_subset_Ici_self
  have e : (fun r => enc (sh v (wd S (M r).w (pl (M r))))) =ᶠ[𝓝[>] t] fun r => enc (sh v (M (min r T))) := by
    filter_upwards [hle h1, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with r hr hrT
    rw [min_eq_left (le_of_lt hrT), ← eq_wd hr]
  refine Tendsto.congr' e ?_
  simp only [min_eq_left ht.le]
  conv_rhs => rw [eq_wd hS]
  simp only [sh_wd]
  refine ((h2.tendsto.mono_left hle).add_const v).prodMk_nhds (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_))
  by_cases hi : i < S.length
  · simp only [hi, dite_true]
    exact (((h3 i hi).tendsto.mono_left hle).add_const v).prodMk_nhds tendsto_const_nhds
  · simp only [hi, dite_false]; exact tendsto_const_nhds

theorem Inv.rc_at (h : Inv F p g S j θ c x) {t : ℝ} (ht : x.1.2.2.1 ≤ t) :
    ∃ S : List (ℝ × ℤ), (∀ᶠ r in 𝓝[≥] t, shape (c.marks r) = S) ∧
      ContinuousWithinAt (fun r => (c.marks r).w) (Ici t) t ∧
      ∀ i < S.length, ContinuousWithinAt (fun r => pl (c.marks r) i) (Ici t) t := by
  have e : ∀ r ∈ Ici t, c.marks r = wd S ((radC (rd F x)).W (r - x.1.2.2.1).toNNReal)
      fun i => (radC (rd F x)).V i (r - x.1.2.2.1).toNNReal := fun r hr => by
    have h1 := h.marks (r - x.1.2.2.1).toNNReal
    rw [Real.coe_toNNReal _ (sub_nonneg.2 (ht.trans hr)), add_sub_cancel, atCut_eq_wd h.held.shp] at h1
    rw [h1, radC_of_mem h.ok.frm.reg.cont]
  have hc : Continuous fun r : ℝ => (r - x.1.2.2.1).toNNReal := continuous_real_toNNReal.comp (continuous_id.sub continuous_const)
  refine ⟨S, ?_, ?_, fun i hi => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [e r hr, shape_wd]
  · refine (((radC_mem (rd F x)).1.comp hc).continuousWithinAt (s := Ici t) (x := t)).congr (fun r hr => ?_) ?_
    · rw [e r hr]; rfl
    · rw [e t self_mem_Ici]; rfl
  · refine ((((radC_mem (rd F x)).2 i).comp hc).continuousWithinAt (s := Ici t) (x := t)).congr (fun r hr => ?_) ?_
    · rw [e r hr, pl_wd _ _ hi]; rfl
    · rw [e t self_mem_Ici, pl_wd _ _ hi]; rfl

/-- **The words of a run are right continuous.** -/
theorem run_rc (hp : p.sector K) (hF : Choice p F) {u : StrictPlan} (hu : u.valid) :
    ∀ᵐ x ∂wpField p.r, RC (runF F u p x.rep).marks := by
  obtain ⟨L, hL⟩ := exists_changes hu
  filter_upwards [start_inv hp hu.1 hF, start_trk hp hu.1 hF (nul_ok hp hF) L] with x h1 h2
  obtain ⟨n, -, hn⟩ := exists_early L (HeldRay.start p x.rep u.first) 0
  rw [runF_eq hL]
  refine run_ind (M := fun c => RC c.marks) (fun c h => h) (fun _ _ => subset_rfl)
    (fun S j θ c z i t x' hs h hm hlt hsv hx' hy h' r => ?_) L _ _ _ _ _ (stage_one hu.1) (h1 n) (fun t => ?_) rfl (h2 n) hn
  · rcases lt_or_ge r t with hr | hr
    swap
    · exact h'.rc_at (hsv.trans_le hr)
    · obtain ⟨S, k1, k2, k3⟩ := hm r
      have hev : ∀ᶠ s in 𝓝[≥] r, (changeF F c p x.rep t i.1.2).marks s = c.marks s := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with s hs
        exact ite_eq_left hs
      have hrr := hev.self_of_nhdsWithin self_mem_Ici
      refine ⟨S, ?_, k2.congr_of_eventuallyEq (hev.mono fun s hs => congrArg CircleWord.w hs) (congrArg CircleWord.w hrr), fun i hi =>
        (k3 i hi).congr_of_eventuallyEq (hev.mono fun s hs => congrArg (fun a => pl a i) hs) (congrArg (fun a => pl a i) hrr)⟩
      filter_upwards [k1, hev] with s h3 h4
      rw [h4, h3]
  · obtain ⟨k, hk⟩ := exists_nat_ge (-t)
    exact (h1 k).rc_at (show -(k : ℝ) ≤ t by linarith)

end IGBlueprint.Lib.N40_2Rep
