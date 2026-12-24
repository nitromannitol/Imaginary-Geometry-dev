import IGBlueprint.Lib.PrintedP4BankedIn
import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.Lib.N28_2FinRay
import IGBlueprint.Lib.N27_1_RecordSupport

/-!
# Two interior lines with the same stopped record

A passage is compared with another one only before a time `T`: live times, positions, the argument of
directed secants and the offset. That is enough for every chart condition at a point drawn before `T`
(`banked_of_agree`) and for the closed trace up to `T` (`trace_of_agree`). Two regular interior lines whose
records `rayPast` up to `T` coincide agree in this sense (`agree_of_rayPast`).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.P4R1D

open IGBlueprint IGBlueprint.Lib IGBlueprint.PrintedIV
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N25_6Fin IGBlueprint.Lib.N27_1Fin
open IGBlueprint.Lib.N62_8Fin

/-- Two passages have the same data before the time `T`. -/
structure AgreeBefore (c c' : Passage) (T : ℝ) : Prop where
  live : c.I ∩ Iio T = c'.I ∩ Iio T
  pos : EqOn c.pos c'.pos (c.I ∩ Iio T)
  arg : ∀ u ∈ c.I ∩ Iio T, ∀ w ∈ c.I ∩ Iio T, u < w → c.arg u w = c'.arg u w
  offset : c.offset = c'.offset

/-- A chart condition at a point drawn before `T` passes from the second passage to the first. -/
theorem banked_of_agree {c c' : Passage} {T τ : ℝ} (hA : AgreeBefore c c' T) (hτ : τ < T)
    {k : ℝ} (h : HField) (V : Set ℂ) (hb : BankedIn k h c' V τ) : BankedIn k h c V τ := by
  intro σ r Φ L α ρ sc hΦ
  have hρc : ContinuousAt ρ 0 :=
    sc.time.continuousAt (Ioo_mem_nhds (neg_lt_zero.2 sc.pos) sc.pos)
  have hρ0 : ρ 0 ∈ Iio T := by rw [sc.at_]; exact hτ
  obtain ⟨δ, hδ, hδρ⟩ := Metric.eventually_nhds_iff_ball.1
    (hρc.eventually (isOpen_Iio.mem_nhds hρ0))
  set m := min δ r with hm
  have hm0 : 0 < m := lt_min hδ sc.pos
  have hmr : m ≤ r := min_le_right _ _
  have hmI : Ioo (-m) m ⊆ Ioo (-r) r := Ioo_subset_Ioo (neg_le_neg hmr) hmr
  have hS : ∀ x ∈ Ioo (-m) m, ρ x ∈ c.I ∩ Iio T := fun x hx =>
    ⟨(sc.mem x (hmI hx)).1, hδρ x (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]
      exact (abs_lt.2 hx).trans_le (min_le_left _ _))⟩
  have hb1 : base m ⊆ base r := fun z hz => ⟨hz.1, hz.2.trans_le hmr⟩
  have hh1 : halfDisk m ⊆ halfDisk r := N26_2.halfDisk_mono hmr
  have hsc : SideChart c' σ τ m Φ L α ρ := by
    refine ⟨hm0, sc.cont.mono hb1, sc.inj.mono hb1, sc.diff.mono hh1,
      ⟨sc.pair.1.mono fun z hz => ⟨hb1 hz.1, hb1 hz.2.1, hz.2.2⟩,
        fun z hz w hw hne => sc.pair.2 z (hb1 hz) w (hb1 hw) hne⟩,
      fun z hz => sc.diag z (hh1 hz), sc.at_, sc.time.mono hmI, sc.mono.mono hmI, fun x hx => ?_⟩
    refine ⟨(hA.live ▸ hS x hx : ρ x ∈ c'.I ∩ Iio T).1, ?_⟩
    exact (sc.mem x (hmI hx)).2.trans (hA.pos (hS x hx))
  obtain ⟨r', hr', hbv⟩ := hb σ m Φ L α ρ hsc (hΦ.mono_left hh1)
  refine ⟨r', ⟨hr'.1, hr'.2.trans hmr⟩, fun x hx y hy hxy => ?_⟩
  have hx' : x ∈ Ioo (-m) m := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hx
  have hy' : y ∈ Ioo (-m) m := Ioo_subset_Ioo (neg_le_neg hr'.2) hr'.2 hy
  have e : bankHeight k c' σ L ρ x y = bankHeight k c σ L ρ x y := by
    have hne : ρ x ≠ ρ y := fun h => by
      have h1 := sc.mono (hmI hx') (hmI hy') hxy
      simp only [h, lt_self_iff_false] at h1
    have hmin : min (ρ x) (ρ y) ∈ c.I ∩ Iio T := by
      rcases min_choice (ρ x) (ρ y) with e | e <;> rw [e]
      exacts [hS x hx', hS y hy']
    have hmax : max (ρ x) (ρ y) ∈ c.I ∩ Iio T := by
      rcases max_choice (ρ x) (ρ y) with e | e <;> rw [e]
      exacts [hS x hx', hS y hy']
    unfold bankHeight
    rw [hA.arg _ hmin _ hmax (min_lt_max.2 hne), hA.offset]
  rw [← e]
  exact hbv x hx y hy hxy

/-- The closed trace up to `T` is the closure of what is drawn before `T`. -/
theorem closure_upTo {c : Passage} {T : ℝ} (ho : IsOpen c.I) (hd : ∀ t ∈ c.I, Iic t ⊆ c.I)
    (hc : ContinuousOn c.pos c.I) :
    closure (c.pos '' (c.I ∩ Iic T)) = closure (c.pos '' (c.I ∩ Iio T)) := by
  refine Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_mono (image_mono (inter_subset_inter_right _ Iio_subset_Iic_self)))
  rintro _ ⟨t, ⟨ht, htT⟩, rfl⟩
  have h1 : t ∈ closure (c.I ∩ Iio T) := by
    have h2 : Iio t ⊆ c.I ∩ Iio T := fun s hs =>
      ⟨hd t ht (mem_Iic.2 (le_of_lt hs)), lt_of_lt_of_le hs (mem_Iic.1 htT)⟩
    exact closure_mono h2 (by rw [closure_Iio]; exact self_mem_Iic)
  exact ((hc.continuousAt (ho.mem_nhds ht)).continuousWithinAt).mem_closure_image h1

theorem trace_of_agree {c c' : Passage} {T : ℝ} (hA : AgreeBefore c c' T)
    (ho : IsOpen c.I) (hd : ∀ t ∈ c.I, Iic t ⊆ c.I) (hc : ContinuousOn c.pos c.I)
    (ho' : IsOpen c'.I) (hd' : ∀ t ∈ c'.I, Iic t ⊆ c'.I) (hc' : ContinuousOn c'.pos c'.I) :
    closure (c.pos '' (c.I ∩ Iic T)) = closure (c'.pos '' (c'.I ∩ Iic T)) := by
  rw [closure_upTo ho hd hc, closure_upTo ho' hd' hc', ← hA.live, image_congr hA.pos]

/-- Two logarithm arcs with the same record at the rational times agree before `T`. -/
private theorem logArc_agree {I I' : Set ℝ} {v v' : ℝ → ℂ} (h : LogArc I v) (h' : LogArc I' v')
    {T : ℝ} (hr : ∀ q : ℚ, (if min (q : ℝ) T ∈ I then v (min (q : ℝ) T) else 0)
      = if min (q : ℝ) T ∈ I' then v' (min (q : ℝ) T) else 0) :
    I ∩ Iio T = I' ∩ Iio T ∧ EqOn v v' (I ∩ Iio T) := by
  have key : ∀ (J J' : Set ℝ) (w w' : ℝ → ℂ), LogArc J w → LogArc J' w' →
      (∀ q : ℚ, (if min (q : ℝ) T ∈ J then w (min (q : ℝ) T) else 0)
        = if min (q : ℝ) T ∈ J' then w' (min (q : ℝ) T) else 0) → J ∩ Iio T ⊆ J' := by
    intro J J' w w' hw hw' hq t ht
    by_contra htJ'
    -- between `t` and a slightly larger live time the first arc is recorded as zero twice
    obtain ⟨u, htu, hu⟩ : ∃ u, t < u ∧ Ico t u ⊆ J ∩ Iio T := by
      obtain ⟨u, htu, hu⟩ := exists_Ico_subset_of_mem_nhds
        (Filter.inter_mem (hw.op.mem_nhds ht.1) (Iio_mem_nhds ht.2)) (exists_gt t)
      exact ⟨u, htu, hu⟩
    have hz : ∀ q : ℚ, (q : ℝ) ∈ Ioo t u → w q = 0 := by
      intro q hqm
      have h1 := hu (Ioo_subset_Ico_self hqm)
      have h2 : min (q : ℝ) T = q := min_eq_left (le_of_lt h1.2)
      have h3 : (q : ℝ) ∉ J' := fun h3 => htJ' (hw'.low _ h3 (mem_Iic.2 hqm.1.le))
      have h4 := hq q
      rwa [h2, ite_eq_left h1.1, ite_eq_right h3] at h4
    obtain ⟨q₁, hq₁, hq₁u⟩ := exists_rat_btwn htu
    obtain ⟨q₂, hq₂, hq₂u⟩ := exists_rat_btwn hq₁u
    have e : (q₁ : ℝ) = q₂ := hw.inj
      (hu (Ioo_subset_Ico_self ⟨hq₁, hq₁u⟩)).1
      (hu (Ioo_subset_Ico_self ⟨hq₁.trans hq₂, hq₂u⟩)).1
      ((hz q₁ ⟨hq₁, hq₁u⟩).trans (hz q₂ ⟨hq₁.trans hq₂, hq₂u⟩).symm)
    exact hq₂.ne e
  have h1 : I ∩ Iio T ⊆ I' := key I I' v v' h h' hr
  have h2 : I' ∩ Iio T ⊆ I := key I' I v' v h' h fun q => (hr q).symm
  have hS : I ∩ Iio T = I' ∩ Iio T :=
    Subset.antisymm (fun t ht => ⟨h1 ht, ht.2⟩) fun t ht => ⟨h2 ht, ht.2⟩
  refine ⟨hS, ?_⟩
  have ho : IsOpen (I ∩ Iio T) := h.op.inter isOpen_Iio
  have hd : (I ∩ Iio T) ⊆ closure ((I ∩ Iio T) ∩ range ((↑) : ℚ → ℝ)) :=
    Rat.denseRange_cast.open_subset_closure_inter ho
  have hq : EqOn v v' ((I ∩ Iio T) ∩ range ((↑) : ℚ → ℝ)) := by
    rintro t ⟨ht, q, rfl⟩
    have h3 : min (q : ℝ) T = q := min_eq_left (le_of_lt ht.2)
    have h4 := hr q
    rwa [h3, ite_eq_left ht.1, ite_eq_left (h1 ht)] at h4
  refine hq.of_subset_closure (h.cont.mono inter_subset_left)
    (h'.cont.mono fun t ht => h1 ht) inter_subset_left hd

/-- **Two regular interior lines with the same record up to `T` agree before `T`.** -/
theorem agree_of_rayPast {Ω Ω' : Type} {z : ℂ} {γ : Ω → Ray} {γ' : Ω' → Ray} {k θ T : ℝ}
    {ω : Ω} {ω' : Ω'} (hf : Fine (around hWin z) (γ ω)) (hf' : Fine (around hWin z) (γ' ω'))
    (hr : rayPast z γ k θ T ω = rayPast z γ' k θ T ω') :
    AgreeBefore (Passage.ray hWin z (γ ω) k θ) (Passage.ray hWin z (γ' ω') k θ) T := by
  have h0 : ∀ a : Ray, deck 0 ∘ Ray.logPath (around hWin z) a = Ray.logPath (around hWin z) a :=
    fun a => funext fun t => by simp [deck]
  have h := hf.logArc 0
  have h' := hf'.logArc 0
  rw [h0] at h h'
  obtain ⟨hS, hE⟩ := logArc_agree h h' (T := T) fun q => congrFun hr q
  set I := Alive (around hWin z) (γ ω) with hI
  set I' := Alive (around hWin z) (γ' ω') with hI'
  set v := Ray.logPath (around hWin z) (γ ω) with hv
  set v' := Ray.logPath (around hWin z) (γ' ω') with hv'
  have hpos : ∀ a : Ray, (Passage.ray hWin z a k θ).pos
      = fun t => Complex.exp (Ray.logPath (around hWin z) a t) + z := fun a => by
    funext t
    show Complex.exp ((deck 0 ∘ Ray.logPath (around hWin z) a) t) + z = _
    rw [h0]
  have harg : ∀ a : Ray, (Passage.ray hWin z a k θ).arg = fun s t =>
      logSecants (Alive (around hWin z) a) (Ray.logPath (around hWin z) a) s t
        + expTurn (Ray.logPath (around hWin z) a s) (Ray.logPath (around hWin z) a t) := fun a => by
    funext s t
    show logSecants (Alive (around hWin z) a) (deck 0 ∘ Ray.logPath (around hWin z) a) s t
        + expTurn ((deck 0 ∘ Ray.logPath (around hWin z) a) s)
          ((deck 0 ∘ Ray.logPath (around hWin z) a) t) = _
    rw [h0]
  refine ⟨hS, fun t ht => ?_, fun u hu w hw huw => ?_, rfl⟩
  · rw [hpos, hpos]
    exact congrArg (fun x => Complex.exp x + z) (hE ht)
  have hu' : u ∈ I' ∩ Iio T := hS ▸ hu
  have hw' : w ∈ I' ∩ Iio T := hS ▸ hw
  have hsub : Iic w ⊆ I ∩ Iio T := fun s hs =>
    ⟨h.low w hw.1 hs, mem_Iio.2 (lt_of_le_of_lt (mem_Iic.1 hs) (mem_Iio.1 hw.2))⟩
  have e1 := N27_1.Q025.logSecants_restrict (J := I) (L := v) (L' := v) (T := w) h.op
    ⟨w, hw.1⟩ h.low h.cont h.inj h.far hw.1 (fun _ _ => rfl) u w huw le_rfl
  have e2 := N27_1.Q025.logSecants_restrict (J := I') (L := v') (L' := v) (T := w) h'.op
    ⟨w, hw'.1⟩ h'.low h'.cont h'.inj h'.far hw'.1
    (fun s hs => hE (hsub hs)) u w huw le_rfl
  rw [harg, harg]
  show logSecants I v u w + expTurn (v u) (v w) = logSecants I' v' u w + expTurn (v' u) (v' w)
  rw [← e1, e2, hE hu, hE hw]

/-- The hypotheses of `trace_of_agree` for a regular interior line. -/
theorem ray_live {z : ℂ} {a : Ray} {k θ : ℝ} (hf : Fine (around hWin z) a) :
    IsOpen (Passage.ray hWin z a k θ).I ∧
      (∀ t ∈ (Passage.ray hWin z a k θ).I, Iic t ⊆ (Passage.ray hWin z a k θ).I) ∧
      ContinuousOn (Passage.ray hWin z a k θ).pos (Passage.ray hWin z a k θ).I := by
  have h := hf.logArc 0
  exact ⟨h.op, h.low, (Complex.continuous_exp.comp_continuousOn h.cont).add continuousOn_const⟩

/-- A regular interior line is within `4 eᵗ` of its starting point at capacity time `t`. -/
theorem norm_ray_le {z : ℂ} {a : Ray} {k θ t : ℝ} (hf : Fine (around hWin z) a)
    (ht : t ∈ (Passage.ray hWin z a k θ).I) :
    ‖(Passage.ray hWin z a k θ).pos t - z‖ ≤ 4 * Real.exp t := by
  obtain ⟨n, hn⟩ := ht
  obtain ⟨hlog, -⟩ := hf.walks.read hn
  have hgeo := hf.walks.geo n
  have hat : (a n).atTip t := (hgeo.2.2.2 t hn).2.1
  have hne : (a n).η t ≠ 0 := ((hf.ord n).2.2 t hn).1
  have h0 : (deck 0 ∘ Ray.logPath (around hWin z) a) t = Ray.logPath (around hWin z) a t := by
    simp [deck]
  have hpos : (Passage.ray hWin z a k θ).pos t - z = (a n).η t := by
    show Complex.exp ((deck 0 ∘ Ray.logPath (around hWin z) a) t) + z - z = _
    rw [h0, hlog, N29_1.exp_tipLog hat hne, add_sub_cancel_right]
  rw [hpos]
  exact (KoebeAreaBound.exterior_estimates hat.1 (mem_insert _ _)).1 _ fun hh =>
    connectedComponentIn_subset _ _ hh ⟨_, mem_insert_of_mem _ ⟨t, self_mem_Iic, rfl⟩, rfl⟩

/-- A regular interior line up to a capacity time has compact closure. -/
theorem isCompact_closure_ray {z : ℂ} {a : Ray} {k θ : ℝ} (hf : Fine (around hWin z) a) (T : ℝ) :
    IsCompact (closure ((Passage.ray hWin z a k θ).pos ''
      ((Passage.ray hWin z a k θ).I ∩ Iic T))) := by
  refine (isCompact_closedBall z (4 * Real.exp T)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  rintro _ ⟨t, ⟨ht, htT⟩, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_ray_le hf ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 htT) (by norm_num))

end IGBlueprint.Lib.P4R1D
