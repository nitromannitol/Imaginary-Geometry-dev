import IGBlueprint.Lib.N8_2ArcDefs
import IGBlueprint.Lib.N8_2CodeCont
import IGBlueprint.Lib.N8_2ArcLaw
import IGBlueprint.Lib.N8_2ArcMeas
import IGBlueprint.Lib.N8_2ArcStable

/-!
Cards 26, 27 and 28 of node 8.2: weak convergence gives proximity of the pushed laws, the wall
flip turns a wall with a top mark far away into a wall with one near mark, and the down side
follows from the pass with one collapsing step.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N8_2Arc
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N7_3Geometry (CodedCursor stepCode idCode remCode CursorGeom)
open IGBlueprint.Lib.N8_2PassPrem (codedArc PassCont)
open IGBlueprint.Lib.N8_2TV (TVLe)
open IGBlueprint.Lib.N8_2Prox (Near)
open IGBlueprint.Lib.N42_1ChartRead (K)
open IGBlueprint.Lib.N42_1RecordOperations (mapCurve compCode)

private theorem valid_iff_list (v : Wall) : v.valid ↔
    (v.steps.map Prod.fst).Pairwise (· < ·) ∧ ∀ x ∈ v.steps, 0 < x.1 := by
  have hpos : ∀ i : v.Idx, v.pos i = (v.steps[i.val]'i.isLt).1 := fun _ => rfl
  constructor
  · rintro ⟨hm, hp⟩
    refine ⟨List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_, fun x hx => ?_⟩
    · rw [List.length_map] at hi hj
      have := hm (show (⟨i, hi⟩ : v.Idx) < ⟨j, hj⟩ from hij)
      simpa [hpos] using this
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact hp ⟨i, hi⟩
  · rintro ⟨hm, hp⟩
    refine ⟨fun a b hab => ?_, fun a => hp _ (List.getElem_mem _)⟩
    have := List.pairwise_iff_getElem.1 hm a.val b.val (by simp) (by simp) hab
    simpa [hpos] using this

private theorem sum_ite_eq_of_nodup {l : List (ℝ × ℝ)} (h : (l.map Prod.fst).Nodup) {a b : ℝ}
    (hm : (a, b) ∈ l) : (l.map fun p => if p.1 = a then p.2 else 0).sum = b := by
  induction l with
  | nil => simp at hm
  | cons x t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · have h0 : (t.map fun p => if p.1 = a then p.2 else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
        exact if_neg fun hpa => h.1 (List.mem_map.2 ⟨p, hp, hpa⟩)
      simp [h0]
    · have hxa : x.1 ≠ a := fun hx => h.1 (hx ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
      rw [if_neg hxa, zero_add]
      exact ih h.2 hm

private theorem sum_idx (v : Wall) (f : ℝ × ℝ → ℝ) :
    (∑ i : v.Idx, f (v.steps[i.val]'i.isLt)) = (v.steps.map f).sum := by
  show (∑ i : Fin v.steps.length, f (v.steps[i.val]'i.isLt)) = _
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map v.steps f

private theorem val_sub_prior (v : Wall) (t : ℝ) :
    v.val t - v.prior t = (v.steps.map fun p => if p.1 = t then p.2 else 0).sum := by
  rw [← sum_idx v fun p => if p.1 = t then p.2 else 0]
  unfold Wall.val Wall.prior
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if v.pos i ≤ t then v.diff i else 0) - (if v.pos i < t then v.diff i else 0) =
    if v.pos i = t then v.diff i else 0
  rcases lt_trichotomy (v.pos i) t with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.2 h, not_lt.2 h.le, h.ne']

private theorem top_eq_sum (v : Wall) : v.top = v.bottom + (v.steps.map Prod.snd).sum := by
  rw [← sum_idx v Prod.snd]
  rfl

private theorem flip_eq {u : Wall} (hu : u.valid) :
    u.flip = ⟨-u.top, u.steps.reverse.map fun x => (x.1⁻¹, x.2)⟩ := by
  obtain ⟨hm, hp⟩ := (valid_iff_list u).1 hu
  have hnd : (u.reverse.steps.map Prod.fst).Nodup := by
    have h : u.reverse.steps.map Prod.fst = (u.steps.map Prod.fst).reverse.map (·⁻¹) := by
      simp [Wall.reverse, List.map_reverse, Function.comp_def]
    rw [h]
    exact (List.nodup_reverse.2 (hm.imp fun h => ne_of_lt h)).map inv_injective
  have hjump : ∀ x ∈ u.steps, u.reverse.val x.1⁻¹ - u.reverse.prior x.1⁻¹ = -x.2 := by
    intro x hx
    rw [val_sub_prior]
    refine sum_ite_eq_of_nodup hnd ?_
    show (x.1⁻¹, -x.2) ∈ u.steps.reverse.map fun x => (x.1⁻¹, -x.2)
    exact List.mem_map.2 ⟨x, List.mem_reverse.2 hx, rfl⟩
  have hsteps : u.flip.steps = u.steps.reverse.map fun x => (x.1⁻¹, x.2) := by
    show u.reverse.steps.map (fun x => (x.1, -(u.reverse.val x.1) - -(u.reverse.prior x.1))) = _
    show (u.steps.reverse.map fun x => (x.1⁻¹, -x.2)).map
      (fun x => (x.1, -(u.reverse.val x.1) - -(u.reverse.prior x.1))) = _
    rw [List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have h := hjump x (List.mem_reverse.1 hx)
    show (x.1⁻¹, -(u.reverse.val x.1⁻¹) - -(u.reverse.prior x.1⁻¹)) = (x.1⁻¹, x.2)
    rw [show -(u.reverse.val x.1⁻¹) - -(u.reverse.prior x.1⁻¹) =
      -(u.reverse.val x.1⁻¹ - u.reverse.prior x.1⁻¹) by ring, h, neg_neg]
  have hbot : u.flip.bottom = -u.top := rfl
  calc u.flip = ⟨u.flip.bottom, u.flip.steps⟩ := rfl
    _ = _ := by rw [hbot, hsteps]

theorem flip_of_wallClose {ρ : ℝ} (hρ : 0 < ρ) {v' v : Wall} (h : WallClose ρ v' v) :
    ∃ (v₁ : Wall) (e : ℝ), v'.flip = nearWall v₁ e ∧ v₁.valid ∧ v₁.bottom = v.flip.bottom ∧
      0 < v.flip.bottom ∧ v.flip.valid ∧ (∀ x ∈ v.flip.steps, x.2 ≠ 0) ∧ 0 < e ∧ e < ρ ∧
      (∀ i, e < v₁.pos i) ∧ v₁.steps.map Prod.snd = v.flip.steps.map Prod.snd ∧
      ∀ j < v.steps.length, ∃ x x' : ℝ, 0 < x ∧ |x' - x| < ρ ∧
        (v.flip.steps.getD j (0,0)).1 = x⁻¹ ∧ (v₁.steps.getD j (0,0)).1 = x'⁻¹ := by
  obtain ⟨hv', hv, htop, hne, hlen, hbot, hstep, hlast, hbig⟩ := h
  obtain ⟨hm, hp⟩ := (valid_iff_list v).1 hv
  obtain ⟨hm', hp'⟩ := (valid_iff_list v').1 hv'
  set n := v.steps.length with hn
  set v₀ := v'.steps.take n with hv₀
  have hn' : n < v'.steps.length := by omega
  set c := (v'.steps.getD n (0,0)).1 with hc
  have hsplit : v'.steps = v₀ ++ [(c, -v.top)] := by
    have h1 : v'.steps = v₀ ++ [v'.steps[n]'hn'] := by
      conv_lhs => rw [← List.take_append_drop n v'.steps]
      rw [List.drop_eq_getElem_cons hn', List.drop_eq_nil_of_le (by omega)]
    have h2 : v'.steps[n]'hn' = (c, -v.top) := by
      rw [hc, ← hlast, List.getD_eq_getElem _ _ hn']
    rwa [h2] at h1
  have hv₀len : v₀.length = n := by rw [hv₀, List.length_take]; omega
  have hgetv₀ : ∀ j < n, v₀.getD j (0,0) = v'.steps.getD j (0,0) := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by omega : j < v₀.length),
      List.getD_eq_getElem _ _ (by omega : j < v'.steps.length)]
    simp [hv₀]
  have hsnd : v₀.map Prod.snd = v.steps.map Prod.snd := by
    refine List.ext_getElem (by simp [hv₀len, hn]) fun j h1 h2 => ?_
    have hj : j < n := by simpa [hv₀len] using h1
    have h3 := (hstep j hj).1
    rw [← hgetv₀ j hj, List.getD_eq_getElem _ _ (by omega : j < v₀.length),
      List.getD_eq_getElem _ _ hj] at h3
    simpa using h3
  have htop' : v'.top = 0 := by
    have hv_top : v.top = v.bottom + (v.steps.map Prod.snd).sum := top_eq_sum v
    rw [top_eq_sum, hsplit, List.map_append, List.sum_append, hsnd, hbot]
    simp
    linarith
  have hpw : (v₀.map Prod.fst).Pairwise (· < ·) ∧ ∀ x ∈ v₀, x.1 < c := by
    have h1 := hm'
    rw [hsplit, List.map_append, List.pairwise_append] at h1
    refine ⟨h1.1, fun x hx => h1.2.2 x.1 (List.mem_map.2 ⟨x, hx, rfl⟩) c (by simp)⟩
  have hv₀pos : ∀ x ∈ v₀, 0 < x.1 := fun x hx => hp' x (hsplit ▸ List.mem_append_left _ hx)
  have hc0 : 0 < c := hp' (c, -v.top) (hsplit ▸ List.mem_append_right _ (by simp))
  set v₁ : Wall := ⟨-v.top, v₀.reverse.map fun x => (x.1⁻¹, x.2)⟩ with hv₁
  have hflip := flip_eq hv
  have hflip' := flip_eq hv'
  have hbotf : v.flip.bottom = -v.top := rfl
  have hstepsf : v.flip.steps = v.steps.reverse.map fun x => (x.1⁻¹, x.2) := by rw [hflip]
  have hv₁valid : v₁.valid := by
    refine (valid_iff_list v₁).2 ⟨?_, fun x hx => ?_⟩
    · show ((v₀.reverse.map fun x => (x.1⁻¹, x.2)).map Prod.fst).Pairwise (· < ·)
      rw [List.map_map, List.pairwise_map, List.pairwise_reverse]
      have h1 := (List.pairwise_map.1 hpw.1)
      exact h1.imp_of_mem fun ha hb hab =>
        inv_strictAnti₀ (hv₀pos _ ha) hab
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact inv_pos.2 (hv₀pos y (List.mem_reverse.1 hy))
  have hfvalid : v.flip.valid := by
    refine (valid_iff_list _).2 ⟨?_, fun x hx => ?_⟩
    · rw [hstepsf, List.map_map, List.pairwise_map, List.pairwise_reverse]
      have h1 := (List.pairwise_map.1 hm)
      exact h1.imp_of_mem fun ha hb hab => inv_strictAnti₀ (hp _ ha) hab
    · rw [hstepsf] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact inv_pos.2 (hp y (List.mem_reverse.1 hy))
  refine ⟨v₁, c⁻¹, ?_, hv₁valid, hbotf.symm, by rw [hbotf]; linarith, hfvalid, ?_,
    inv_pos.2 hc0, ?_, ?_, ?_, ?_⟩
  · rw [hflip', htop', neg_zero, nearWall]
    congr 1
    rw [hsplit, List.reverse_append]
    simp [hv₁]
  · intro x hx
    rw [hstepsf] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hne y (List.mem_reverse.1 hy)
  · have h1 : ρ⁻¹ < c := hbig
    have := inv_strictAnti₀ (inv_pos.2 hρ) h1
    rwa [inv_inv] at this
  · intro i
    have hmem : (v₁.steps[i.val]'i.isLt) ∈ v₁.steps := List.getElem_mem _
    obtain ⟨y, hy, hye⟩ := List.mem_map.1 hmem
    have hy' := List.mem_reverse.1 hy
    show c⁻¹ < (v₁.steps[i.val]'i.isLt).1
    rw [← hye]
    exact inv_strictAnti₀ (hv₀pos y hy') (hpw.2 y hy')
  · show (v₀.reverse.map fun x => (x.1⁻¹, x.2)).map Prod.snd = v.flip.steps.map Prod.snd
    rw [hstepsf, List.map_map, List.map_map]
    show v₀.reverse.map Prod.snd = v.steps.reverse.map Prod.snd
    rw [List.map_reverse, List.map_reverse, hsnd]
  · intro j hj
    have hk : n - 1 - j < n := by omega
    refine ⟨(v.steps.getD (n-1-j) (0,0)).1, (v'.steps.getD (n-1-j) (0,0)).1, ?_, (hstep _ hk).2, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ hk]
      exact hp _ (List.getElem_mem _)
    · rw [hstepsf, List.getD_eq_getElem _ _ (by simpa [hn] using hj), List.getD_eq_getElem _ _ hk]
      simp [List.getElem_reverse, hn]
    · rw [← hgetv₀ _ hk]
      show ((v₀.reverse.map fun x => (x.1⁻¹, x.2)).getD j (0,0)).1 = _
      rw [List.getD_eq_getElem _ _ (by simpa [hv₀len] using hj),
        List.getD_eq_getElem _ _ (by omega : n - 1 - j < v₀.length)]
      simp [List.getElem_reverse, hv₀len]

private theorem measurable_steps' : Measurable fun u : Wall => u.steps :=
  measurable_snd.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))

private theorem measurable_bottom' : Measurable fun u : Wall => u.bottom :=
  measurable_fst.comp (comap_measurable (fun w : Wall => (w.bottom, w.steps)))

private theorem measurable_sndD' (j : ℕ) : Measurable fun u : Wall => (u.steps.getD j (0,0)).2 := by
  have h : Measurable fun o : Option (ℝ × ℝ) => (o.getD (0,0)).2 := by
    convert N7_3Base.measurable_option_snd using 1
    funext o; cases o <;> rfl
  convert h.comp ((N42_1ListCode.measurable_get j).comp measurable_steps') using 1
  funext u; simp [List.getD_eq_getElem?_getD]

private theorem measurableSet_pattern (S : Finset (ℝ × List ℝ)) :
    MeasurableSet {u : Wall | (u.bottom, u.steps.map Prod.snd) ∈ S} := by
  have h : {u : Wall | (u.bottom, u.steps.map Prod.snd) ∈ S} =
      ⋃ s ∈ S, ({u : Wall | u.bottom = s.1} ∩ ({u | u.steps.length = s.2.length} ∩
        ⋂ j : ℕ, {u | j < s.2.length → (u.steps.getD j (0,0)).2 = s.2.getD j 0})) := by
    ext u
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
    constructor
    · intro hu
      refine ⟨_, hu, rfl, by simp, fun j hj => ?_⟩
      have hj' : j < u.steps.length := by simpa using hj
      rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj]
      simp
    · rintro ⟨⟨b, l⟩, hs, hb, hlen, hj⟩
      have hl : u.steps.map Prod.snd = l := by
        refine List.ext_getElem (by simpa using hlen) fun j h1 h2 => ?_
        have h3 : j < u.steps.length := by simpa using h1
        have h4 := hj j h2
        rw [List.getD_eq_getElem _ _ h3, List.getD_eq_getElem _ _ h2] at h4
        simpa using h4
      rw [hb, hl]
      exact hs
  rw [h]
  refine S.measurableSet_biUnion fun s _ => ?_
  refine (measurableSet_eq_fun measurable_bottom' measurable_const).inter
    ((measurableSet_eq_fun (N7_3Base.measurable_marks_length.comp measurable_steps')
      measurable_const).inter (MeasurableSet.iInter fun j => ?_))
  by_cases hj : j < s.2.length
  · simpa only [hj, true_implies] using
      measurableSet_eq_fun (measurable_sndD' j) (measurable_const (a := s.2.getD j 0))
  · simp [hj]

private def wallValues (w : Wall) : Finset ℝ :=
  insert 0 (Finset.univ.powerset.image fun T : Finset w.Idx => w.bottom + ∑ i ∈ T, w.diff i)

private theorem val_mem_wallValues (w : Wall) (t : ℝ) : w.val t ∈ wallValues w := by
  refine Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨Finset.univ.filter fun i => w.pos i ≤ t, Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩)
  rw [Finset.sum_filter]
  rfl

/-- A valid wall whose values lie in `V` almost everywhere has its bottom and all jumps among
`V` and its differences. -/
private theorem wall_data_mem {v : Wall} (hv : v.valid) {V : Finset ℝ}
    (hae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), v.val r ∈ V) :
    v.bottom ∈ V ∧ ∀ x ∈ v.steps, x.2 ∈ (V ×ˢ V).image fun p => p.1 - p.2 := by
  obtain ⟨hm, hp⟩ := (valid_iff_list v).1 hv
  have hae' : ∀ᵐ r ∂volume, 0 < r → v.val r ∈ V := (ae_restrict_iff' measurableSet_Ioi).1 hae
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ r ∈ Ioo a b, v.val r ∈ V := by
    intro a b ha hab
    by_contra h
    push Not at h
    have h0 : volume (Ioo a b) = 0 := by
      refine measure_mono_null (t := {r | ¬(0 < r → v.val r ∈ V)}) (fun r hr hc => ?_) (ae_iff.1 hae')
      exact h r hr (hc (lt_of_le_of_lt ha hr.1))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  set l := v.steps.map Prod.fst with hl
  have hval : ∀ (j : ℕ) (r : ℝ), j ≤ v.steps.length →
      (∀ i < j, ∀ hi : i < v.steps.length, (v.steps[i]).1 ≤ r) →
      (∀ i, j ≤ i → ∀ hi : i < v.steps.length, r < (v.steps[i]).1) →
      v.val r = v.bottom + ((v.steps.take j).map Prod.snd).sum := by
    intro j r hj h1 h2
    have h3 : (v.steps.map fun p => if p.1 ≤ r then p.2 else 0).sum =
        ((v.steps.take j).map Prod.snd).sum := by
      conv_lhs => rw [← List.take_append_drop j v.steps]
      rw [List.map_append, List.sum_append]
      have h4 : (v.steps.take j).map (fun p => if p.1 ≤ r then p.2 else 0) =
          (v.steps.take j).map Prod.snd := by
        refine List.map_congr_left fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_take] at hi
        rw [List.getElem_take]
        exact if_pos (h1 i (by omega) (by omega))
      have h5 : ((v.steps.drop j).map fun p => if p.1 ≤ r then p.2 else 0).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        rw [List.length_drop] at hi
        rw [List.getElem_drop]
        exact if_neg (not_le.2 (h2 (j + i) (by omega) (by omega)))
      rw [h4, h5, add_zero]
    rw [← h3, ← sum_idx v fun p => if p.1 ≤ r then p.2 else 0]
    rfl
  have hlt : ∀ i j (hi : i < v.steps.length) (hj : j < v.steps.length), i < j →
      (v.steps[i]).1 < (v.steps[j]).1 := fun i j hi hj hij => by
    have := List.pairwise_iff_getElem.1 hm i j (by rw [hl, List.length_map]; exact hi)
      (by rw [hl, List.length_map]; exact hj) hij
    simpa [hl] using this
  have hpart : ∀ j ≤ v.steps.length, v.bottom + ((v.steps.take j).map Prod.snd).sum ∈ V := by
    intro j hj
    set a : ℝ := if h : 0 < j then (v.steps[j - 1]'(by omega)).1 else 0 with ha
    set b : ℝ := if h : j < v.steps.length then (v.steps[j]).1 else a + 1 with hb
    have ha0 : 0 ≤ a := by
      rw [ha]; split_ifs
      exacts [(hp _ (List.getElem_mem _)).le, le_rfl]
    have hab : a < b := by
      rw [hb]; split_ifs with h
      · rw [ha]; split_ifs with h'
        · exact hlt _ _ _ _ (by omega)
        · exact hp _ (List.getElem_mem _)
      · linarith
    obtain ⟨r, hr, hrV⟩ := key a b ha0 hab
    rwa [hval j r hj ?_ ?_] at hrV
    · intro i hij hi
      have h0 : 0 < j := by omega
      have h1 : (v.steps[i]).1 ≤ a := by
        rw [ha, dif_pos h0]
        rcases (show i ≤ j - 1 by omega).eq_or_lt with h | h
        · simp only [h, le_refl]
        · exact (hlt _ _ _ _ h).le
      exact h1.trans hr.1.le
    · intro i hji hi
      have h0 : j < v.steps.length := by omega
      have h1 : b ≤ (v.steps[i]).1 := by
        rw [hb, dif_pos h0]
        rcases hji.eq_or_lt with h | h
        · simp only [h, le_refl]
        · exact (hlt _ _ _ _ h).le
      exact hr.2.trans_le h1
  refine ⟨by simpa using hpart 0 (Nat.zero_le _), fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  refine Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨hpart (i + 1) hi, hpart i hi.le⟩, ?_⟩
  show _ - _ = _
  simp only [add_sub_add_left_eq_sub, List.map_take]
  rw [List.sum_take_succ _ i (by simpa using hi), List.getElem_map]
  ring

private def listsUpTo (D : Finset ℝ) : ℕ → Finset (List ℝ)
  | 0 => {[]}
  | m + 1 => insert [] ((D ×ˢ listsUpTo D m).image fun p => p.1 :: p.2)

private theorem mem_listsUpTo (D : Finset ℝ) : ∀ (m : ℕ) (l : List ℝ), l.length ≤ m →
    (∀ x ∈ l, x ∈ D) → l ∈ listsUpTo D m := by
  intro m
  induction m with
  | zero =>
    intro l h _
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    simp [this, listsUpTo]
  | succ m ih =>
    intro l h hD
    cases l with
    | nil => simp [listsUpTo]
    | cons a t =>
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a, t), Finset.mem_product.2
        ⟨hD a (by simp), ih t (by simpa using h) fun x hx => hD x (by simp [hx])⟩, rfl⟩)

theorem finite_patterns {k : ℝ} (hk : ordinary k) {w : Wall} (hw : w.valid) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (ℝ × List ℝ), (passLaw k .left w)
      {c | ((remOf w c).bottom, (remOf w c).steps.map Prod.snd) ∉ S} ≤ ENNReal.ofReal ε := by
  set μ := (passWord k .left w).field k with hμ
  set N := w.steps.length + 1
  have h73 := N7_3.n7_3_strict k .left w hk hw
  haveI : IsProbabilityMeasure μ := h73.2.1
  have hcm : Measurable fun h : HField =>
      codedArc k .left (passWord k .left w) N h :=
    (N8_2From73.measurable_codedArc_joint k .left N).comp (measurable_const.prodMk measurable_id)
  set X : HField → Wall := fun h => remOf w (codedArc k .left (passWord k .left w) N h) with hX
  have hrem : Measurable (remOf w) := by
    have hm : Measurable fun c : Curve => (fun _ => (c, default, true, id) :
        ℕ → Curve × Word × Bool × (Sph → Sph)) := by
      exact measurable_pi_iff.2 fun _ => measurable_id.prodMk measurable_const
    exact (N7_3Geometry.measurable_remCode .left w).comp hm
  have hXm : Measurable X := hrem.comp hcm
  have hgood : ∀ᵐ h ∂μ, (X h).bottom ∈ wallValues w ∧ ∀ x ∈ (X h).steps,
      x.2 ∈ (wallValues w ×ˢ wallValues w).image fun p => p.1 - p.2 := by
    have harc := N8_2From73.ae_codedArc_pass hk .left (fun h => upPass k .left w h)
      (fun _ => rfl) (fun _ => rfl) (Eventually.of_forall fun _ => hw) h73.2.2.2.1
    filter_upwards [h73.2.2.1, harc] with h hh ha
    set p := upPass k .left w h with hp
    have hg := hh.1
    let q : N7_3Geometry.TermArc := ⟨k, .left, w, h, p.arc⟩
    have hqg : q.good := ⟨trivial, hg.2.1, hg.2.2.1, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2.1,
      hg.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2⟩
    have hXq : X h = q.remaining := by
      have h1 : codedArc k .left (passWord k .left w) N h = p.arc := ha N (Nat.lt_succ_self _)
      show remOf w (codedArc k .left (passWord k .left w) N h) = _
      rw [h1]
      exact N7_3Geometry.remCode_eq_termArc (p := q) rfl rfl hqg rfl
    rw [hXq]
    have hd := hqg.2.2.2.2.2.2.1
    refine wall_data_mem hd.1 ?_
    refine hd.2.2.mono fun r hr => ?_
    rw [hr]
    unfold N7_3Geometry.TermArc.exposed
    split_ifs
    · exact val_mem_wallValues w _
    · exact Finset.mem_insert_self _ _
  have htight : ∃ m : ℕ, μ {h | m < (X h).steps.length} ≤ ENNReal.ofReal ε := by
    have hlen : Measurable fun h => (X h).steps.length :=
      N7_3Base.measurable_marks_length.comp (measurable_steps'.comp hXm)
    have hmeas : ∀ m : ℕ, MeasurableSet {h | m < (X h).steps.length} := fun m =>
      hlen measurableSet_Ioi
    have hT : Tendsto (fun m : ℕ => μ {h | m < (X h).steps.length}) atTop
        (𝓝 (μ (⋂ m : ℕ, {h | m < (X h).steps.length}))) :=
      tendsto_measure_iInter_atTop (fun m => (hmeas m).nullMeasurableSet)
        (fun a b hab h hh => lt_of_le_of_lt hab hh) ⟨0, measure_ne_top _ _⟩
    have h0 : (⋂ m : ℕ, {h | m < (X h).steps.length}) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun h hh => ?_
      have h2 : (X h).steps.length < (X h).steps.length := mem_iInter.1 hh (X h).steps.length
      exact lt_irrefl _ h2
    rw [h0, measure_empty] at hT
    obtain ⟨m, hm⟩ := (hT.eventually_le_const (ENNReal.ofReal_pos.2 hε)).exists
    exact ⟨m, hm⟩
  obtain ⟨m, hm⟩ := htight
  set S : Finset (ℝ × List ℝ) :=
    wallValues w ×ˢ listsUpTo ((wallValues w ×ˢ wallValues w).image fun p => p.1 - p.2) m with hS
  refine ⟨S, ?_⟩
  have hset : MeasurableSet {c : Curve | ((remOf w c).bottom, (remOf w c).steps.map Prod.snd) ∉ S} :=
    ((measurableSet_pattern S).preimage hrem).compl
  show Measure.map (codedArc k .left (passWord k .left w) N) μ _ ≤ _
  rw [Measure.map_apply hcm hset]
  refine le_trans (measure_mono_ae ?_) hm
  filter_upwards [hgood] with h hh hbad
  show m < (X h).steps.length
  by_contra hc
  refine hbad (Finset.mem_product.2 ⟨hh.1, mem_listsUpTo _ _ _ ?_ fun y hy => ?_⟩)
  · rw [List.length_map]; exact not_lt.1 hc
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hh.2 x hx

private theorem near_of_tendsto {μ : ℕ → Measure Curve} {ν : Measure Curve}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (h : Tendsto (N8_2DownCont.toPM μ hμ) atTop (𝓝 ⟨ν, hν⟩)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Near ε (ENNReal.ofReal ε) (μ n) ν ∧ Near ε (ENNReal.ofReal ε) ν (μ n) := by
  set e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Curve) with he
  have h1 := (e.continuous.tendsto _).comp h
  filter_upwards [Metric.tendsto_nhds.1 h1 ε hε] with n hn
  have h2 : (levyProkhorovEDist (μ n) ν).toReal < ε := by
    rw [LevyProkhorov.dist_probabilityMeasure_def] at hn
    exact hn
  haveI := hμ n
  have h3 : levyProkhorovEDist (μ n) ν < ENNReal.ofReal ε :=
    (ENNReal.lt_ofReal_iff_toReal_lt (levyProkhorovEDist_ne_top _ _)).2 h2
  refine ⟨?_, N8_2DownCont.near_of_levyProkhorovEDist_lt' hε.le h3⟩
  exact N8_2DownCont.near_of_levyProkhorovEDist_lt' hε.le (levyProkhorovEDist_comm (μ n) ν ▸ h3)

private theorem tendsto_of_weakFor {μ : ℕ → Measure Curve} {ν : Measure Curve}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (h : WeakFor Curve.fd atTop μ ν) :
    Tendsto (N8_2DownCont.toPM μ hμ) atTop (𝓝 ⟨ν, hν⟩) := by
  refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun f hf hfl => ?_
  obtain ⟨C, hC⟩ := hf
  obtain ⟨L, hL⟩ := hfl
  show Tendsto (fun n => ∫ x, f x ∂μ n) atTop (𝓝 (∫ x, f x ∂ν))
  refine h f (fun x ε hε => ?_) ⟨C + |f (Curve.const (pt 0))|, fun x => ?_⟩
  · refine ⟨ε / (L + 1), by positivity, fun y hy => ?_⟩
    have h1 := hL.dist_le_mul x y
    rw [Real.dist_eq, CurveBorel.dist_eq_fd] at h1
    refine lt_of_le_of_lt h1 ?_
    rw [lt_div_iff₀ (by positivity)] at hy
    have h0 : 0 ≤ Curve.fd x y := by rw [← CurveBorel.dist_eq_fd]; exact dist_nonneg
    nlinarith
  · have h1 := hC x (Curve.const (pt 0))
    rw [Real.dist_eq] at h1
    have h2 := abs_sub_abs_le_abs_sub (f x) (f (Curve.const (pt 0)))
    linarith

theorem eventually_near_of_weakFor {μ : ℕ → Measure Curve} {ν : Measure Curve}
    (hμ : ∀ n, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    (h : WeakFor Curve.fd atTop μ ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Near ε (ENNReal.ofReal ε) (μ n) ν ∧ Near ε (ENNReal.ofReal ε) ν (μ n) :=
  near_of_tendsto hμ hν (tendsto_of_weakFor hμ hν h) hε


section Moving

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace K := isCompact_iff_compactSpace.1 isClosed_closure.isCompact

theorem near_map_moving {μ : ℕ → Measure Curve} {ν : Measure Curve} (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (hν : IsProbabilityMeasure ν) (h : WeakFor Curve.fd atTop μ ν)
    (hμt : ∀ n, ∀ᵐ c ∂μ n, c.trace ⊆ closure half) (hνt : ∀ᵐ c ∂ν, c.trace ⊆ closure half)
    {F : ℕ → C(K,Sph)} {F₀ : C(K,Sph)} (hF : Tendsto F atTop (𝓝 F₀)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, Near ε (ENNReal.ofReal ε) ((μ n).map (mapCurve (F n))) (ν.map (mapCurve F₀)) ∧
      Near ε (ENNReal.ofReal ε) (ν.map (mapCurve F₀)) ((μ n).map (mapCurve (F n))) := by
  have hP := N8_2Factor.isProbabilityMeasure_codedKernel hμ
  set e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := Curve) with he
  have hφ : Continuous fun c : Curve => c.map (N8_2CodeCont.foldChart F₀) :=
    N17_2Chart.continuous_mapCurve (N8_2CodeCont.continuous_foldChart F₀)
  have hae : ∀ m : Measure Curve, (∀ᵐ c ∂m, c.trace ⊆ closure half) →
      m.map (mapCurve F₀) = m.map fun c : Curve => c.map (N8_2CodeCont.foldChart F₀) := fun m hm =>
    Measure.map_congr (hm.mono fun c hc => N8_2CodeCont.mapCurve_eq_foldChart F₀ hc)
  have hνP : IsProbabilityMeasure (ν.map (mapCurve F₀)) := by
    rw [hae ν hνt]
    exact (Measure.isProbabilityMeasure_map_iff hφ.measurable.aemeasurable).2 hν
  have hfix : Tendsto (fun n => N8_2DownCont.toPM (N8_2Factor.codedKernel μ) hP (F₀, n)) atTop
      (𝓝 ⟨ν.map (mapCurve F₀), hνP⟩) := by
    have h1 := ((ProbabilityMeasure.continuous_map hφ).tendsto _).comp (tendsto_of_weakFor hμ hν h)
    have h2 : (⟨ν.map (mapCurve F₀), hνP⟩ : ProbabilityMeasure Curve) =
        ProbabilityMeasure.map (⟨ν, hν⟩ : ProbabilityMeasure Curve)
          fun c : Curve => c.map (N8_2CodeCont.foldChart F₀) :=
      ProbabilityMeasure.toMeasure_injective (hae ν hνt)
    rw [h2]
    refine h1.congr fun n => ProbabilityMeasure.toMeasure_injective ?_
    exact (hae (μ n) (hμt n)).symm
  have hmov : Tendsto (fun n => N8_2DownCont.toPM (N8_2Factor.codedKernel μ) hP (F n, n)) atTop
      (𝓝 ⟨ν.map (mapCurve F₀), hνP⟩) := by
    refine e.isInducing.tendsto_nhds_iff.2 ?_
    have h1 := (e.continuous.tendsto _).comp hfix
    refine h1.congr_dist ?_
    refine Metric.tendsto_nhds.2 fun r hr => ?_
    filter_upwards [hF (Metric.ball_mem_nhds F₀ (by positivity : (0:ℝ) < r / 3))] with n hn
    replace hn : dist (F n) F₀ < r / 3 := hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
    have h2 := N8_2CodeCont.dist_codedKernel_fst_le hμ hμt hn n
    exact lt_of_le_of_lt h2 (by linarith)
  exact near_of_tendsto (fun n => hP (F n, n)) hνP hmov hε

end Moving

/-! ### Card 28: the down side from the pass with one collapsing step -/

section Down

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
  PathMeasurable.sph_borel

local instance : CompactSpace N42_1ChartRead.K :=
  isCompact_iff_compactSpace.1 isClosed_closure.isCompact

private theorem measurableSet_wallGood :
    MeasurableSet {v : Wall | v.valid ∧ v.top < 0 ∧ ∀ x ∈ v.steps, x.2 ≠ 0} := by
  have h : {v : Wall | v.valid ∧ v.top < 0 ∧ ∀ x ∈ v.steps, x.2 ≠ 0} =
      {v : Wall | v.valid ∧ ∀ i : v.Idx, v.diff i ≠ 0} ∩ {v | -(v.flip.bottom) < 0} := by
    ext v
    have ht : -(v.flip.bottom) = v.top := by simp [Wall.flip, Wall.change, Wall.reverse]
    have hj : (∀ x ∈ v.steps, x.2 ≠ 0) ↔ ∀ i : v.Idx, v.diff i ≠ 0 := by
      constructor
      · intro h i; exact h _ (List.get_mem _ _)
      · intro h x hx
        obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hx
        exact h i
    simp only [mem_setOf_eq, mem_inter_iff, ht, hj]
    tauto
  rw [h]
  refine N7_3Base.measurableSet_wall_valid_nonzero.inter (measurableSet_lt ?_ measurable_const)
  exact (measurable_bottom'.comp N7_3Base.measurable_wall_flip).neg

private theorem measurable_fstD' (j : ℕ) : Measurable fun u : Wall => (u.steps.getD j (0,0)).1 := by
  have h : Measurable fun o : Option (ℝ × ℝ) => (o.getD (0,0)).1 := by
    convert N7_3Base.measurable_option_fst using 1
    funext o; cases o <;> rfl
  convert h.comp ((N42_1ListCode.measurable_get j).comp measurable_steps') using 1
  funext u; simp [List.getD_eq_getElem?_getD]

private theorem passWord_right_atSide (k : ℝ) {u : Wall} (hu : u.valid) :
    (passWord k .right u).atSide .right = (0, -2 + u.bottom) :: u.steps := by
  obtain ⟨hm, -⟩ := (valid_iff_list u).1 hu
  have hnd : (u.steps.map Prod.fst).Nodup := hm.imp fun h => ne_of_lt h
  have h1 : (passWord k .right u).atSide .right = (u.change fun x => -2 + x).marks .right := rfl
  have h2 : (u.change fun x => -2 + x).steps = u.steps := by
    show u.steps.map (fun x => (x.1, (-2 + u.val x.1) - (-2 + u.prior x.1))) = u.steps
    conv_rhs => rw [← List.map_id u.steps]
    refine List.map_congr_left fun x hx => ?_
    have h : u.val x.1 - u.prior x.1 = x.2 := by
      rw [val_sub_prior]; exact sum_ite_eq_of_nodup hnd hx
    refine Prod.ext rfl ?_
    show (-2 + u.val x.1) - (-2 + u.prior x.1) = x.2
    rw [← h]; ring
  rw [h1]
  show (0, -2 + u.bottom) :: (u.change fun x => -2 + x).steps.map
    (fun x => (Side.right.sign * x.1, x.2)) = _
  rw [h2]
  congr 1
  conv_rhs => rw [← List.map_id u.steps]
  refine List.map_congr_left fun x _ => ?_
  simp [Side.sign]

private theorem flip_getD {v : Wall} (hv : v.valid) {j : ℕ} (hj : j < v.steps.length) :
    (v.flip.steps.getD j (0,0)).1 = ((v.steps.getD (v.steps.length - 1 - j) (0,0)).1)⁻¹ := by
  have h : v.flip.steps = v.steps.reverse.map fun x => (x.1⁻¹, x.2) := by rw [flip_eq hv]
  have h1 : j < (v.steps.reverse.map fun x => (x.1⁻¹, x.2)).length := by simpa using hj
  have h2 : v.steps.length - 1 - j < v.steps.length := by omega
  rw [h, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, List.getElem_map,
    List.getElem_reverse]

private theorem flip_length {v : Wall} (hv : v.valid) : v.flip.steps.length = v.steps.length := by
  rw [flip_eq hv]; simp

private theorem getD_pos {v : Wall} (hv : v.valid) {j : ℕ} (hj : j < v.steps.length) :
    0 < (v.steps.getD j (0,0)).1 := by
  rw [List.getD_eq_getElem _ _ hj]
  exact ((valid_iff_list v).1 hv).2 _ (List.getElem_mem hj)

private theorem ae_passLaw_trace {k : ℝ} (hk : ordinary k) {u : Wall} (hu : u.valid) :
    ∀ᵐ c ∂passLaw k .right u, c.trace ⊆ closure half := by
  have hT : MeasurableSet {c : Curve | c.trace ⊆ closure half} :=
    (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet
  refine (ae_map_iff (N8_2PassPrem.measurable_codedArc _ _ _ _).aemeasurable hT).2 ?_
  exact (ae_codedArc_trace hk (N7_3Base.passWord_ok hk .right hu) _).mono fun h hh => hh.1

/-- **Card 28.** The down side holds once the pass with one collapsing step converges. -/
theorem arcDown_of_flipCollapse {k : ℝ} (hk : ordinary k) (hcont : PassCont k)
    (hflip : ∀ {u : Wall}, u.valid → 0 < u.bottom → (∀ x ∈ u.steps, x.2 ≠ 0) → ∀ {v : ℕ → Wall},
      (∀ n, (v n).valid) → (∀ n, (v n).bottom = u.bottom) →
      (∀ n, (v n).steps.map Prod.snd = u.steps.map Prod.snd) →
      (∀ j, Tendsto (fun n => ((v n).steps.getD j (0,0)).1) atTop (𝓝 (u.steps.getD j (0,0)).1)) →
      ∀ {e : ℕ → ℝ}, (∀ n, 0 < e n) → (∀ n i, e n < (v n).pos i) → Tendsto e atTop (𝓝 0) →
      WeakFor Curve.fd atTop (fun n => passLaw k .right (nearWall (v n) (e n)))
        (passLaw k .right u)) :
    ArcDown k := by
  intro w hw htop ε hε
  set ν := (passLaw k .left w).map (obs w) with hν
  haveI := isProbabilityMeasure_passLaw hk .left w
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (measurable_obs w).aemeasurable).2 inferInstance
  obtain ⟨S, hS⟩ := finite_patterns hk hw (half_pos hε)
  set η : ℝ≥0∞ := ENNReal.ofReal (ε / 2 / (S.card + 1)) with hη
  have hη0 : η ≠ 0 := by
    rw [hη]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  -- one compact set for each pattern
  set Pp : ℝ × List ℝ → Set (C(K,Sph) × Wall) := fun p =>
    {y | y.2.bottom = p.1 ∧ y.2.steps.map Prod.snd = p.2} with hPp
  set Φ : (p : ℝ × List ℝ) → C(K,Sph) × Wall → C(K,Sph) × (Fin p.2.length → ℝ) := fun p y =>
    (y.1, fun i => (y.2.steps.getD i.val (0,0)).1) with hΦ
  have hPm : ∀ p, MeasurableSet (Pp p) := by
    intro p
    have h := (measurableSet_pattern {p}).preimage
      (measurable_snd : Measurable fun y : C(K,Sph) × Wall => y.2)
    have e : Pp p = (fun y : C(K,Sph) × Wall => y.2) ⁻¹'
        {u : Wall | (u.bottom, u.steps.map Prod.snd) ∈ ({p} : Finset (ℝ × List ℝ))} := by
      ext y
      simp [hPp, Prod.ext_iff]
    rw [e]; exact h
  have hΦm : ∀ p, Measurable (Φ p) := fun p =>
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => (measurable_fstD' i.val).comp measurable_snd)
  have hL : ∀ p : ℝ × List ℝ, ∃ L : Set (C(K,Sph) × (Fin p.2.length → ℝ)),
      L ⊆ {z | (∀ i, 0 < z.2 i) ∧ StrictMono z.2} ∧ IsCompact L ∧
      ν (Pp p ∩ Φ p ⁻¹' ({z | (∀ i, 0 < z.2 i) ∧ StrictMono z.2} \ L)) ≤ η := by
    intro p
    set G : Set (C(K,Sph) × (Fin p.2.length → ℝ)) := {z | (∀ i, 0 < z.2 i) ∧ StrictMono z.2} with hG
    have hGm : MeasurableSet G := by
      have e : G = (⋂ i : Fin p.2.length, {z | 0 < z.2 i}) ∩
          ⋂ i : Fin p.2.length, ⋂ j : Fin p.2.length, {z | i < j → z.2 i < z.2 j} := by
        ext z
        simp only [hG, mem_setOf_eq, mem_inter_iff, mem_iInter]
        exact Iff.rfl
      rw [e]
      have hc : ∀ i : Fin p.2.length, Measurable fun z : C(K,Sph) × (Fin p.2.length → ℝ) => z.2 i :=
        fun i => (measurable_pi_apply i).comp measurable_snd
      refine (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hc i)).inter
        (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
      by_cases hij : i < j
      · simpa only [hij, true_implies] using measurableSet_lt (hc i) (hc j)
      · simp [hij]
    obtain ⟨L, hLG, hLc, hLm⟩ := hGm.exists_isCompact_diff_lt
      (μ := (ν.restrict (Pp p)).map (Φ p)) (measure_ne_top _ _) hη0
    refine ⟨L, hLG, hLc, ?_⟩
    rw [Measure.map_apply (hΦm p) (hGm.diff hLc.measurableSet),
      Measure.restrict_apply ((hGm.diff hLc.measurableSet).preimage (hΦm p)), inter_comm] at hLm
    exact hLm.le
  choose L hLG hLc hLν using hL
  set A : Set (C(K,Sph) × Wall) :=
    {y | y.2.valid ∧ y.2.top < 0 ∧ ∀ x ∈ y.2.steps, x.2 ≠ 0}ᶜ ∪
      ⋃ p ∈ S, (Pp p ∩ Φ p ⁻¹' L p) with hA
  have hAm : MeasurableSet A := by
    refine (measurableSet_wallGood.preimage measurable_snd).compl.union
      (S.measurableSet_biUnion fun p _ => (hPm p).inter ((hLc p).measurableSet.preimage (hΦm p)))
  have hAν : ν Aᶜ ≤ ENNReal.ofReal ε := by
    set N : Set (C(K,Sph) × Wall) :=
      {y | (y.2.bottom, y.2.steps.map Prod.snd) ∉ S} with hN
    have hNm : MeasurableSet N := ((measurableSet_pattern S).preimage measurable_snd).compl
    have hNν : ν N ≤ ENNReal.ofReal (ε / 2) := by
      rw [hν, Measure.map_apply (measurable_obs w) hNm]
      exact hS
    have hsub : Aᶜ ⊆ N ∪ ⋃ p ∈ S, (Pp p ∩
        Φ p ⁻¹' ({z | (∀ i, 0 < z.2 i) ∧ StrictMono z.2} \ L p)) := by
      intro y hy
      rw [hA, compl_union, compl_compl] at hy
      obtain ⟨hg, hnot⟩ := hy
      by_cases hmem : (y.2.bottom, y.2.steps.map Prod.snd) ∈ S
      · refine Or.inr (mem_iUnion₂.2 ⟨_, hmem, ⟨rfl, rfl⟩, ?_, fun hin => ?_⟩)
        · have hlen : (y.2.steps.map Prod.snd).length = y.2.steps.length := List.length_map _
          refine ⟨fun i => ?_, fun i j hij => ?_⟩
          · exact getD_pos hg.1 (hlen ▸ i.isLt)
          · have hi : i.val < y.2.steps.length := hlen ▸ i.isLt
            have hj : j.val < y.2.steps.length := hlen ▸ j.isLt
            show (y.2.steps.getD i.val (0,0)).1 < (y.2.steps.getD j.val (0,0)).1
            have hpw := List.pairwise_iff_getElem.1 ((valid_iff_list y.2).1 hg.1).1
              i.val j.val (by simpa using hi) (by simpa using hj) hij
            rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
            simpa using hpw
        · exact hnot (mem_iUnion₂.2 ⟨_, hmem, ⟨rfl, rfl⟩, hin⟩)
      · exact Or.inl hmem
    have hsum : ∑ p ∈ S, ν (Pp p ∩
        Φ p ⁻¹' ({z | (∀ i, 0 < z.2 i) ∧ StrictMono z.2} \ L p)) ≤ ENNReal.ofReal (ε / 2) := by
      refine (Finset.sum_le_card_nsmul S _ η fun p _ => hLν p).trans ?_
      rw [nsmul_eq_mul, hη, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ν Aᶜ ≤ ν N + ν (⋃ p ∈ S, (Pp p ∩
          Φ p ⁻¹' ({z | (∀ i, 0 < z.2 i) ∧ StrictMono z.2} \ L p))) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          add_le_add hNν ((measure_biUnion_finset_le _ _).trans hsum)
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  have key : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y' y, Close ρ y' y → y ∈ A →
      Near ε (ENNReal.ofReal ε) (downKer k y') (downKer k y) := by
    by_contra hc
    push Not at hc
    have hseq : ∀ n : ℕ, ∃ y' y, Close (1 / (n + 1)) y' y ∧ y ∈ A ∧
        ¬ Near ε (ENNReal.ofReal ε) (downKer k y') (downKer k y) := fun n => hc _ (by positivity)
    choose y' y hclose hyA hnear using hseq
    have hpat : ∀ n, ∃ p ∈ S, y n ∈ Pp p ∩ Φ p ⁻¹' L p := by
      intro n
      rcases hyA n with h | h
      · exact absurd ⟨(hclose n).2.2.1, (hclose n).2.2.2.1, (hclose n).2.2.2.2.1⟩ h
      · simpa only [mem_iUnion, exists_prop] using h
    have hfreq : ∃ p ∈ S, ∃ᶠ n in atTop, y n ∈ Pp p ∩ Φ p ⁻¹' L p := by
      by_contra h
      push Not at h
      have h' : ∀ᶠ n in atTop, ∀ p ∈ S, y n ∉ Pp p ∩ Φ p ⁻¹' L p :=
        (Finset.eventually_all S).2 h
      obtain ⟨n, hn⟩ := h'.exists
      obtain ⟨p, hpS, hpn⟩ := hpat n
      exact hn p hpS hpn
    obtain ⟨p, -, hp⟩ := hfreq
    obtain ⟨φ, hφ, hφp⟩ := extraction_of_frequently_atTop hp
    obtain ⟨m, hm⟩ : ∃ m, m = p.2.length := ⟨_, rfl⟩
    obtain ⟨z, hz, ψ, hψ, hlim⟩ := (hLc p).tendsto_subseq
      (x := fun n => Φ p (y (φ n))) fun n => (hφp n).2
    obtain ⟨σ, hσdef⟩ : ∃ σ : ℕ → ℕ, σ = φ ∘ ψ := ⟨_, rfl⟩
    have hσ : StrictMono σ := hσdef ▸ hφ.comp hψ
    have hmem : ∀ n, y (σ n) ∈ Pp p := fun n => by rw [hσdef]; exact (hφp (ψ n)).1
    have hlimσ : Tendsto (fun n => Φ p (y (σ n))) atTop (𝓝 z) := by rw [hσdef]; exact hlim
    obtain ⟨F₀, hF₀⟩ : ∃ F, F = z.1 := ⟨_, rfl⟩
    obtain ⟨x₀, hx₀⟩ : ∃ x : Fin m → ℝ, ∀ i : Fin p.2.length, z.2 i = x (i.cast hm.symm) :=
      ⟨fun i => z.2 (i.cast hm), fun i => by simp⟩
    have hx0 : ∀ i : Fin m, 0 < x₀ i := fun i => by
      have h := (hLG p hz).1 (i.cast hm)
      rw [hx₀] at h
      simpa using h
    have hxm : StrictMono x₀ := fun i j hij => by
      have h := (hLG p hz).2 (show i.cast hm < j.cast hm from hij)
      rw [hx₀, hx₀] at h
      simpa using h
    have h1 : Tendsto (fun n => (y (σ n)).1) atTop (𝓝 F₀) := hF₀ ▸ hlimσ.fst_nhds
    have h2 : ∀ i : Fin m,
        Tendsto (fun n => ((y (σ n)).2.steps.getD i.val (0,0)).1) atTop (𝓝 (x₀ i)) := fun i => by
      have h := tendsto_pi_nhds.1 hlimσ.snd_nhds (i.cast hm)
      rw [hx₀] at h
      have e : (fun n => (Φ p (y (σ n))).2 (i.cast hm)) =
          fun n => ((y (σ n)).2.steps.getD i.val (0,0)).1 := rfl
      rw [e] at h
      exact h
    have hvv : ∀ n, (y (σ n)).2.valid := fun n => (hclose (σ n)).2.2.1
    have hvlen : ∀ n, (y (σ n)).2.steps.length = m := fun n => by
      rw [hm, ← (hmem n).2, List.length_map]
    set u₀ : Wall := ⟨p.1, List.ofFn fun i : Fin m => (x₀ i, p.2.get (i.cast hm))⟩ with hu0
    have hu0len : u₀.steps.length = m := by simp [hu0]
    have hu0snd : u₀.steps.map Prod.snd = p.2 := by
      show (List.ofFn fun i : Fin m => (x₀ i, p.2.get (i.cast hm))).map Prod.snd = p.2
      subst hm
      rw [List.map_ofFn]
      exact List.ofFn_get p.2
    have hu0fst : ∀ j (hj : j < m), (u₀.steps.getD j (0,0)).1 = x₀ ⟨j, hj⟩ := by
      intro j hj
      rw [List.getD_eq_getElem _ _ (hu0len.symm ▸ hj)]
      simp [hu0]
    have hu0v : u₀.valid := by
      refine (valid_iff_list u₀).2 ⟨?_, fun x hx => ?_⟩
      · show ((List.ofFn fun i : Fin m => (x₀ i, p.2.get (i.cast hm))).map Prod.fst).Pairwise (· < ·)
        rw [List.map_ofFn, List.pairwise_ofFn]
        exact fun i j hij => hxm hij
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        exact hx0 i
    have htopeq : ∀ n, (y (σ n)).2.top = u₀.top := fun n => by
      rw [top_eq_sum, top_eq_sum, hu0snd, (hmem n).2, (hmem n).1]
    have hu0top : u₀.top < 0 := htopeq 0 ▸ (hclose (σ 0)).2.2.2.1
    have hu0j : ∀ x ∈ u₀.steps, x.2 ≠ 0 := by
      intro x hx
      have h : x.2 ∈ (y (σ 0)).2.steps.map Prod.snd := by
        rw [(hmem 0).2, ← hu0snd]
        exact List.mem_map_of_mem hx
      obtain ⟨x', hx', e⟩ := List.mem_map.1 h
      exact e ▸ (hclose (σ 0)).2.2.2.2.1 x' hx'
    have hfv : u₀.flip.valid := N7_2Algebra.Wall.valid_flip hu0v
    have hfvn : ∀ n, (y (σ n)).2.flip.valid := fun n => N7_2Algebra.Wall.valid_flip (hvv n)
    have hflen : u₀.flip.steps.length = m := by rw [flip_length hu0v, hu0len]
    have hflenn : ∀ n, (y (σ n)).2.flip.steps.length = m := fun n => by
      rw [flip_length (hvv n), hvlen n]
    have hfbot : ∀ n, (y (σ n)).2.flip.bottom = u₀.flip.bottom := fun n => by
      show -(y (σ n)).2.top = -u₀.top
      rw [htopeq n]
    have hfsnd : ∀ n, (y (σ n)).2.flip.steps.map Prod.snd = u₀.flip.steps.map Prod.snd := by
      intro n
      rw [flip_eq (hvv n), flip_eq hu0v]
      show ((y (σ n)).2.steps.reverse.map fun x => (x.1⁻¹, x.2)).map Prod.snd =
        (u₀.steps.reverse.map fun x => (x.1⁻¹, x.2)).map Prod.snd
      rw [List.map_map, List.map_map]
      show (y (σ n)).2.steps.reverse.map Prod.snd = u₀.steps.reverse.map Prod.snd
      rw [List.map_reverse, List.map_reverse, (hmem n).2, hu0snd]
    have hrev : ∀ j, j < m → Tendsto (fun n => ((y (σ n)).2.steps.getD (m - 1 - j) (0,0)).1) atTop
        (𝓝 (u₀.steps.getD (m - 1 - j) (0,0)).1) := by
      intro j hj
      have h : m - 1 - j < m := by omega
      rw [hu0fst _ h]
      exact h2 ⟨_, h⟩
    have hrevpos : ∀ j, j < m → 0 < (u₀.steps.getD (m - 1 - j) (0,0)).1 := fun j hj =>
      getD_pos hu0v (by rw [hu0len]; omega)
    have hzero : ∀ (v : Wall), v.steps.length = m → ∀ j, m ≤ j → (v.steps.getD j (0,0)).1 = 0 := by
      intro v hv j hj
      rw [List.getD_eq_default _ _ (hv ▸ hj)]
    have hfconv : ∀ j, Tendsto (fun n => ((y (σ n)).2.flip.steps.getD j (0,0)).1) atTop
        (𝓝 (u₀.flip.steps.getD j (0,0)).1) := by
      intro j
      by_cases hj : j < m
      · have e1 : ∀ n, ((y (σ n)).2.flip.steps.getD j (0,0)).1 =
            (((y (σ n)).2.steps.getD (m - 1 - j) (0,0)).1)⁻¹ := fun n => by
          rw [flip_getD (hvv n) (by rw [hvlen n]; exact hj), hvlen n]
        have e2 : (u₀.flip.steps.getD j (0,0)).1 = ((u₀.steps.getD (m - 1 - j) (0,0)).1)⁻¹ := by
          rw [flip_getD hu0v (by rw [hu0len]; exact hj), hu0len]
        simp only [e1, e2]
        exact (hrev j hj).inv₀ (hrevpos j hj).ne'
      · have e1 : ∀ n, ((y (σ n)).2.flip.steps.getD j (0,0)).1 = 0 := fun n =>
          hzero _ (hflenn n) j (not_lt.1 hj)
        simp only [e1, hzero _ hflen j (not_lt.1 hj)]
        exact tendsto_const_nhds
    -- the pass with the limit wall, without collapse
    have hmov : N8_2PassPrem.PassMoving (passWord k .right u₀.flip)
        (fun n => passWord k .right (y (σ n)).2.flip) := by
      have hr : (passWord k .right u₀.flip).atSide .right =
          (0, -2 + u₀.flip.bottom) :: u₀.flip.steps := passWord_right_atSide k hfv
      have hrn : ∀ n, (passWord k .right (y (σ n)).2.flip).atSide .right =
          (0, -2 + (y (σ n)).2.flip.bottom) :: (y (σ n)).2.flip.steps := fun n =>
        passWord_right_atSide k (hfvn n)
      have hl : ∀ u : Wall, (passWord k .right u).atSide .left = [(0, avoid k)] := fun u => rfl
      have hpos0 : ∀ (v : Wall), v.valid → v.steps.length = m → ∀ j,
          ((v.steps.getD j (0,0)).1 = 0 ↔ m ≤ j) := by
        intro v hv hlen j
        constructor
        · intro h
          by_contra hc
          exact (getD_pos hv (hlen.symm ▸ not_le.1 hc)).ne' h
        · exact hzero v hlen j
      refine ⟨fun n s => ?_, fun n s i => ?_, fun s i => ?_, fun s i j hi hij n => ?_⟩
      · cases s
        · rw [hl, hl]
        · rw [hr, hrn, List.map_cons, List.map_cons, hfbot n, hfsnd n]
      · cases s
        · simp only [N8_2PassPrem.pos, hl]
        · cases i with
          | zero => simp [N8_2PassPrem.pos, hr, hrn]
          | succ i =>
            simp only [N8_2PassPrem.pos, hr, hrn, List.getD_cons_succ]
            rw [hpos0 _ hfv hflen, hpos0 _ (hfvn n) (hflenn n)]
      · cases s
        · simp only [N8_2PassPrem.pos, hl]
          exact tendsto_const_nhds
        · cases i with
          | zero =>
            simp only [N8_2PassPrem.pos, hr, hrn, List.getD_cons_zero]
            exact tendsto_const_nhds
          | succ i =>
            simp only [N8_2PassPrem.pos, hr, hrn, List.getD_cons_succ]
            exact hfconv i
      · cases s
        · refine absurd ?_ hi
          simp only [N8_2PassPrem.pos, hl]
          cases i <;> simp
        · have hsucc : ∀ a, N8_2PassPrem.pos (passWord k .right u₀.flip) .right a ≠ 0 →
              ∃ a', a = a' + 1 ∧ a' < m := by
            intro a ha
            cases a with
            | zero => simp [N8_2PassPrem.pos, hr] at ha
            | succ a =>
              simp only [N8_2PassPrem.pos, hr, List.getD_cons_succ] at ha
              exact ⟨a, rfl, not_le.1 fun h => ha ((hpos0 _ hfv hflen a).2 h)⟩
          obtain ⟨a, rfl, ha⟩ := hsucc i hi
          obtain ⟨b, rfl, hb⟩ := hsucc j (hij ▸ hi)
          simp only [N8_2PassPrem.pos, hr, List.getD_cons_succ] at hij
          rw [flip_getD hu0v (by rw [hu0len]; exact ha), flip_getD hu0v (by rw [hu0len]; exact hb),
            hu0len, inv_inj, hu0fst _ (by omega), hu0fst _ (by omega)] at hij
          have hab := congrArg Fin.val (hxm.injective hij)
          simp only at hab
          rw [show a = b by omega]
    have hsep : N7_3Base.sepSiteCount .right (passWord k .right u₀.flip) < m + 1 :=
      lt_of_le_of_lt (N7_3Base.sepSiteCount_passWord_le k .right u₀.flip) (by omega)
    have hW := hcont .right _ _ (N7_3Base.passWord_ok hk .right hfv)
      (fun n => N7_3Base.passWord_ok hk .right (hfvn n)) hmov (m + 1) hsep
    have hlaw : ∀ u : Wall, u.steps.length = m → passLaw k .right u =
        ((passWord k .right u).field k).map (codedArc k .right (passWord k .right u) (m + 1)) := by
      intro u hu
      unfold passLaw
      rw [hu]
    rw [← hlaw _ hflen] at hW
    have hW' : WeakFor Curve.fd atTop (fun n => passLaw k .right (y (σ n)).2.flip)
        (passLaw k .right u₀.flip) := by
      have e : (fun n => passLaw k .right (y (σ n)).2.flip) = fun n =>
          ((passWord k .right (y (σ n)).2.flip).field k).map
            (codedArc k .right (passWord k .right (y (σ n)).2.flip) (m + 1)) :=
        funext fun n => hlaw _ (hflenn n)
      rw [e]; exact hW
    have hA1 := near_map_moving (fun n => isProbabilityMeasure_passLaw hk .right _)
      (isProbabilityMeasure_passLaw hk .right _) hW'
      (fun n => ae_passLaw_trace hk (hfvn n)) (ae_passLaw_trace hk hfv) h1 (half_pos hε)
    -- the collapsing walls
    have hfl := fun n => flip_of_wallClose (ρ := 1 / ((σ n : ℝ) + 1)) (by positivity)
      (hclose (σ n)).2
    choose v1 e hf1 hv1 hv1bot _ _ _ he0 heρ hev hv1snd hv1pos using hfl
    have he : Tendsto e atTop (𝓝 0) := by
      have h : Tendsto (fun n => 1 / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
      exact squeeze_zero (fun n => (he0 n).le) (fun n => (heρ n).le) h
    have hρ0 : Tendsto (fun n => 1 / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop
    have hv1len : ∀ n, (v1 n).steps.length = m := fun n => by
      have h := congrArg List.length (hv1snd n)
      rwa [List.length_map, List.length_map, hflenn n] at h
    have hv1conv : ∀ j, Tendsto (fun n => ((v1 n).steps.getD j (0,0)).1) atTop
        (𝓝 (u₀.flip.steps.getD j (0,0)).1) := by
      intro j
      by_cases hj : j < m
      · have h := fun n => hv1pos n j (by rw [hvlen n]; exact hj)
        choose x x' hx hxx hxf hxv using h
        have hxeq : ∀ n, x n = ((y (σ n)).2.steps.getD (m - 1 - j) (0,0)).1 := fun n => by
          have h := hxf n
          rw [flip_getD (hvv n) (by rw [hvlen n]; exact hj), hvlen n, inv_inj] at h
          exact h.symm
        have hxt : Tendsto x atTop (𝓝 (u₀.steps.getD (m - 1 - j) (0,0)).1) := by
          rw [funext hxeq]; exact hrev j hj
        have hxt' : Tendsto x' atTop (𝓝 (u₀.steps.getD (m - 1 - j) (0,0)).1) := by
          have hd : Tendsto (fun n => x' n - x n) atTop (𝓝 0) :=
            squeeze_zero_norm (fun n => (Real.norm_eq_abs _).le.trans (hxx n).le) hρ0
          simpa using hd.add hxt
        have e2 : (u₀.flip.steps.getD j (0,0)).1 = ((u₀.steps.getD (m - 1 - j) (0,0)).1)⁻¹ := by
          rw [flip_getD hu0v (by rw [hu0len]; exact hj), hu0len]
        simp only [hxv, e2]
        exact hxt'.inv₀ (hrevpos j hj).ne'
      · have e1 : ∀ n, ((v1 n).steps.getD j (0,0)).1 = 0 := fun n =>
          hzero _ (hv1len n) j (not_lt.1 hj)
        simp only [e1, hzero _ hflen j (not_lt.1 hj)]
        exact tendsto_const_nhds
    have hC := hflip (u := u₀.flip) hfv (by show 0 < -u₀.top; linarith)
      (by
        intro x hx
        have h : x.2 ∈ u₀.flip.steps.map Prod.snd := List.mem_map_of_mem hx
        rw [flip_eq hu0v] at h
        simp only [List.map_map, List.mem_map, List.mem_reverse, Function.comp] at h
        obtain ⟨x', hx', ex⟩ := h
        exact ex ▸ hu0j x' hx')
      (v := v1) hv1 (fun n => (hv1bot n).trans (hfbot n)) (fun n => (hv1snd n).trans (hfsnd n))
      hv1conv (e := e) he0 hev he
    have h1' : Tendsto (fun n => (y' (σ n)).1) atTop (𝓝 F₀) := by
      refine h1.congr_dist (squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hρ0)
      refine (ContinuousMap.dist_le (by positivity)).2 fun a => ?_
      rw [dist_comm]
      exact (CurveBorel.dist_le_sdist _ _).trans ((hclose (σ n)).1 a).le
    have htr' : ∀ n, ∀ᵐ c ∂passLaw k .right (nearWall (v1 n) (e n)), c.trace ⊆ closure half := by
      intro n
      rw [← hf1 n]
      exact ae_passLaw_trace hk (N7_2Algebra.Wall.valid_flip (hclose (σ n)).2.1)
    have hB1 := near_map_moving (fun n => isProbabilityMeasure_passLaw hk .right _)
      (isProbabilityMeasure_passLaw hk .right _) hC htr' (ae_passLaw_trace hk hfv) h1'
      (half_pos hε)
    obtain ⟨n, hAn, hBn⟩ := (hA1.and hB1).exists
    refine hnear (σ n) ?_
    have h := N8_2Prox.near_trans hBn.1 hAn.2
    rw [add_halves, ← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves,
      ← hf1 n] at h
    exact h
  obtain ⟨ρ, hρ, hkey⟩ := key
  exact ⟨ρ, hρ, A, hAm, hAν, hkey⟩

end Down

end IGBlueprint.Lib.N8_2Arc
