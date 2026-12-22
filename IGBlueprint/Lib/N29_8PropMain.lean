import IGBlueprint.Lib.N29_8PropDet

/-!
# Node 29.8, proper domains: the graph in one lens

`Twin`: a pair of rays of the plane with its field which agrees with the pair of rays in the domain as long as the
rays stay in the window `V`, up to a common number of turns. `lens_graph`: if every compact set of the domain is in
such a window, the clause of node 29.8 holds.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_8Prop
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N29_5Fin IGBlueprint.Lib.N29_7Fin
  IGBlueprint.Lib.N29_8Lens

/-- The translation by `M` turns. -/
def tn (M : ℤ) : ℂ := fullTurn * M * I

theorem exp_tn (M : ℤ) : cexp (tn M) = 1 := exp_turns M

/-- The pair of the plane agrees with the pair in the domain in the window `V`. -/
structure Twin {U : Window} (p : Seed) (θ φ : ℝ) (h : Fld U) (x y : Ray) (V : Window)
    (e : PlaneRay) (B : Ray) (g : PlaneField) (M : ℤ) : Prop where
  fine : Fine e
  below : Below e.tipLog (deck 1 ∘ e.tipLog)
  part : logPartition (sheets p θ e.sequence 0) (sheets p φ B 0) (sheets p θ e.sequence 1)
  line : ProperLine (sheets p φ B 0).pos
  graph : ∀ l : Lens, l.based p θ e.sequence → l.scaled →
    l.transit p φ B = graphPath p.q (coneWord p ((φ - θ) * p.σ)) (l.field p φ g)
  fld : ∃ W : Window, W ≤ U ∧ points V ⊆ points W ∧
    restrictField W h = restrictField W (shift g (M * p.r))
  fst : ∀ T ∈ (Passage.logLine (around U 0) x p θ 0).I,
    (∀ u ≤ T, cexp ((Passage.logLine (around U 0) x p θ 0).pos u) ∈ points V) →
      ∀ j, Cmp (Passage.logLine (around U 0) x p θ j) (sheets p θ e.sequence j) (tn M) T
  snd : ∀ T ∈ (Passage.logLine (around U 0) y p φ 0).I,
    (∀ u ≤ T, cexp ((Passage.logLine (around U 0) y p φ 0).pos u) ∈ points V) →
      Cmp (Passage.logLine (around U 0) y p φ 0) (sheets p φ B 0) (tn M) T
  thd : ∀ T, (∀ u ≤ T, cexp ((sheets p φ B 0).pos u) ∈ points V) →
      Cmp (Passage.logLine (around U 0) y p φ 0) (sheets p φ B 0) (tn M) T

variable {U V : Window} {p : Seed} {θ φ : ℝ} {h : Fld U} {x y : Ray} {e : PlaneRay} {B : Ray}
  {g : PlaneField} {M : ℤ} {l : Lens} {T : ℝ}

theorem closure_physical (hK : IsCompact (closure (points l.dom))) :
    IsCompact (closure l.physical) ∧ closure l.physical = cexp '' closure (points l.dom) := by
  have h1 : IsCompact (cexp '' closure (points l.dom)) := hK.image Complex.continuous_exp
  have h2 : closure l.physical = cexp '' closure (points l.dom) :=
    Subset.antisymm (closure_minimal (image_mono subset_closure) h1.isClosed)
      (image_closure_subset_closure_image Complex.continuous_exp)
  exact ⟨h2 ▸ h1, h2⟩

section Twin
variable (tw : Twin p θ φ h x y V e B g M)
include tw

theorem Twin.line' (j : ℤ) (hj : j = 0 ∨ j = 1) : ProperLine (sheets p θ e.sequence j).pos := by
  rcases hj with rfl | rfl
  · rw [sheet_zero tw.fine]; exact tw.fine.line
  · rw [(sheet_line tw.fine p θ 1).2.1]; exact N29_7Fin.properLine_deck tw.fine

/-- **The lens of the domain is a lens of the ray of the plane.** -/
theorem Twin.incident (hv : l.valid) (hK : IsCompact (closure (points l.dom)))
    (hT : T ∈ (Passage.logLine (around U 0) x p θ 0).I)
    (hw : l.walls ((Passage.logLine (around U 0) x p θ 0).packedTo T)
      ((Passage.logLine (around U 0) x p θ 1).packedTo T))
    (hd : Disjoint l.physical (cexp '' ((Passage.logLine (around U 0) x p θ 0).pos '' Iic T)))
    (hV : ∀ u ≤ T, cexp ((Passage.logLine (around U 0) x p θ 0).pos u) ∈ points V) :
    (shL l (tn M)).walls ((sheets p θ e.sequence 0).packedTo T) ((sheets p θ e.sequence 1).packedTo T) ∧
      (shL l (tn M)).incident (sheets p θ e.sequence 0) (sheets p θ e.sequence 1) := by
  have c0 := tw.fst T hT hV 0
  have c1 := tw.fst T hT hV 1
  have h1 := walls_plane hv hK (tw.line' 0 (Or.inl rfl)) (tw.line' 1 (Or.inr rfl)) c0 c1 hw
  refine ⟨h1, lens_of_stopped e tw.fine tw.below p θ T _ (valid_shL hv hK _) (compact_shL hK) h1 ?_⟩
  rw [physical_shL l (exp_tn M)]
  refine hd.mono_right ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨_, ⟨u, hu, rfl⟩, by rw [c0.pos u hu, exp_shL (exp_tn M)]⟩

/-- **The calibrated lens of the chosen scale.** -/
theorem Twin.exists_lens (hv : l.valid) (hK : IsCompact (closure (points l.dom)))
    (hU : closure l.physical ⊆ points U) (hinj : InjOn cexp (points l.dom))
    (hT : T ∈ (Passage.logLine (around U 0) x p θ 0).I ∩ (Passage.logLine (around U 0) x p θ 1).I)
    (hw : l.walls ((Passage.logLine (around U 0) x p θ 0).packedTo T)
      ((Passage.logLine (around U 0) x p θ 1).packedTo T))
    (hd : Disjoint l.physical (cexp '' ((Passage.logLine (around U 0) x p θ 0).pos '' Iic T)))
    (hV : ∀ u ≤ T, cexp ((Passage.logLine (around U 0) x p θ 0).pos u) ∈ points V) :
    ∃ j : Lens, j.dom = l.dom ∧
      j.completeIn U (Passage.logLine (around U 0) x p θ 0) (Passage.logLine (around U 0) x p θ 1) ∧
      j.scaled ∧ j.calibrated (Passage.logLine (around U 0) x p θ 0) (Passage.logLine (around U 0) x p θ 1) := by
  have c0 := tw.fst T hT.1 hV 0
  have c1 := tw.fst T hT.1 hV 1
  have l0 := tw.line' 0 (Or.inl rfl)
  have l1 := tw.line' 1 (Or.inr rfl)
  obtain ⟨hw', hinc⟩ := tw.incident hv hK hT.1 hw hd hV
  obtain ⟨n, hn⟩ := exists_based tw.fine p θ tw.part hinc
  obtain ⟨hL, -⟩ := exists_cellmap tw.fine p θ hn.1
  obtain ⟨r, hr, hsc⟩ := exists_scale hL
  set k0 : Lens := turnBy (shL l (tn M)) n
  have hkb : (dil k0 r).based p θ e.sequence := based_dil hr hn
  have hkv := hkb.1.1
  have hkw : (dil k0 r).walls ((sheets p θ e.sequence 0).packedTo T) ((sheets p θ e.sequence 1).packedTo T) :=
    walls_dil hr (l := k0) hw'
  have hkK : IsCompact (closure (points (dil k0 r).dom)) := compact_shL (c := tn M) hK
  have hexp : cexp (-tn M) = 1 := by rw [Complex.exp_neg, exp_tn, inv_one]
  have hdom : (shL (dil k0 r) (-tn M)).dom = l.dom := by
    refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
    show w + -tn M + tn M ∈ points l.dom ↔ w ∈ points l.dom
    rw [neg_add_cancel_right]
  have hphys : (shL (dil k0 r) (-tn M)).physical = l.physical := by
    unfold Lens.physical; rw [hdom]
  have hneg : ∀ {a a' : Passage}, Cmp a a' (tn M) T → ∀ t ≤ T, a.pos t = a'.pos t - -tn M := fun hc t ht => by
    rw [hc.pos t ht]; ring
  refine ⟨shL (dil k0 r) (-tn M), hdom, ⟨valid_shL hkv hkK _, by rw [hdom]; exact hK, by rw [hphys]; exact hU,
    by rw [hdom]; exact hinj, T, hT, walls_back hkv hkK l0 l1 c0 c1 hkw, by rw [hphys]; exact hd⟩,
    (scaled_shL hexp).2 hsc, ?_, ?_⟩
  · exact agrees_shL (wall_time hkv l0 hkw.1 hkw.2.2.1) c0.dom' c0.dom c0.inj (hneg c0)
      (fun s t hst ht => (c0.arg s t hst ht).symm) hkb.2.1
  · exact agrees_shL (wall_time hkv l1 hkw.2.1 hkw.2.2.2) c1.dom' c1.dom c1.inj (hneg c1)
      (fun s t hst ht => (c1.arg s t hst ht).symm) hkb.2.2

omit tw in
/-- The points of a wall of the lens in the domain. -/
theorem wall_time' {a a' : Passage} (hc : Cmp a a' (tn M) T) (hv : l.valid) (ha : ProperLine a'.pos) {s : Side}
    (hp : (a.packedTo T).precedes l.entry l.exit)
    (hb : ((a.packedTo T).between l.entry l.exit).openTrace = bank l.chart s) :
    ∀ x ∈ s.ray, ∃ u ≤ T, l.liftMap ((x : ℝ) : ℂ) = a.pos u := by
  rw [hc.packed] at hp hb
  intro x hx
  obtain ⟨u, hu, h1⟩ := wall_time (a := up a' (tn M)) hv (properLine_add ha _) hp hb x hx
  exact ⟨u, hu, h1.trans (by show a'.pos u + tn M = _; rw [hc.pos u hu, sub_add_cancel])⟩

/-- **The traversal of the lens by the second ray.** -/
theorem Twin.crossing (hv : l.valid) (hK : IsCompact (closure (points l.dom)))
    (hU : closure l.physical ⊆ points V)
    (hT : T ∈ (Passage.logLine (around U 0) x p θ 0).I)
    (hw : l.walls ((Passage.logLine (around U 0) x p θ 0).packedTo T)
      ((Passage.logLine (around U 0) x p θ 1).packedTo T))
    (hd : Disjoint l.physical (cexp '' ((Passage.logLine (around U 0) x p θ 0).pos '' Iic T)))
    (hV : ∀ u ≤ T, cexp ((Passage.logLine (around U 0) x p θ 0).pos u) ∈ points V)
    (hsc : l.scaled)
    (hcal : l.calibrated (Passage.logLine (around U 0) x p θ 0) (Passage.logLine (around U 0) x p θ 1))
    {s : ℝ} (hs : s ∈ (Passage.logLine (around U 0) y p φ 0).I)
    (hsV : ∀ u ≤ s, cexp ((Passage.logLine (around U 0) y p φ 0).pos u) ∈ points V)
    (hse : packed ((Passage.logLine (around U 0) y p φ 0).pos s) = l.entry) :
    ∃ t ∈ (Passage.logLine (around U 0) y p φ 0).I, s < t ∧
      packed ((Passage.logLine (around U 0) y p φ 0).pos t) = l.exit ∧
        l.crosses ((Passage.logLine (around U 0) y p φ 0).packedTo t) ∧
        l.traversal ((Passage.logLine (around U 0) y p φ 0).packedTo t) =
          graphPath p.q (coneWord p ((φ - θ) * p.σ)) (l.field p φ h) := by
  set b := Passage.logLine (around U 0) y p φ 0 with hbdef
  set b' := sheets p φ B 0 with hb'def
  have c0 := tw.fst T hT hV 0
  have c1 := tw.fst T hT hV 1
  have l0 := tw.line' 0 (Or.inl rfl)
  have l1 := tw.line' 1 (Or.inr rfl)
  obtain ⟨hw', hinc⟩ := tw.incident hv hK hT hw hd hV
  have hbased : (shL l (tn M)).based p θ e.sequence := by
    refine ⟨hinc, ?_, ?_⟩
    · exact agrees_shL (wall_time' c0 hv l0 hw.1 hw.2.2.1) c0.dom c0.dom' (l0.inj.injOn) c0.pos c0.arg hcal.1
    · exact agrees_shL (wall_time' c1 hv l1 hw.2.1 hw.2.2.2) c1.dom c1.dom' (l1.inj.injOn) c1.pos c1.arg hcal.2
  -- the field
  obtain ⟨W, hWU, hVW, hfg⟩ := tw.fld
  obtain ⟨hL, -⟩ := exists_cellmap tw.fine p θ hinc
  have hpr : l.project = cexp ∘ (shL l (tn M)).liftMap := (project_shL l (exp_tn M)).symm
  have hfield : l.field p φ h = (shL l (tn M)).field p φ g := by
    refine field_shL hWU (fun z hz => hVW (hU (subset_closure hz))) ?_ ?_ ?_ (corr_cont tw.fine hinc φ) hfg
    · rw [hpr]; exact hL.diff.cexp
    · rw [hpr]; exact (slit_of_partition tw.fine p θ tw.part hinc).2
    · intro z hz
      rw [hpr, ← physical_shL l (exp_tn M)]
      exact ⟨_, hL.maps hz, rfl⟩
  -- the crossing in the plane
  have hvs := valid_shL hv hK (tn M)
  have hKs := compact_shL (c := tn M) hK
  obtain ⟨S, S', hX, htrav⟩ := cross_data hvs hKs tw.line (tw.part.2.2.2.2.2.1 _ hinc)
  obtain ⟨hen, hex⟩ := ends_eq hv hK
  have cs := tw.snd s hs hsV
  have hbs : b.pos s = unpack l.entry := by rw [← hse]; exact (unpack_pk _).symm
  have hs1 : s = N29_5Fin.lt S := by
    refine tw.line.inj (pk_injective (OnePoint.coe_injective ?_))
    show pt (pk (b'.pos s)) = pt (pk (b'.pos (N29_5Fin.lt S)))
    rw [← hX.entry, cs.pos s le_rfl]
    show _ = pt (pk (unpack l.entry - tn M))
    rw [← hbs]
  set t := N29_5Fin.lt S' with htdef
  have hst : s < t := by rw [hs1]; exact lt_strictMono hX.hS hX.hS' hX.lt
  have ct : Cmp b b' (tn M) t := by
    refine tw.thd t fun u hu => ?_
    rcases le_total u s with hus | hus
    · show cexp (b'.pos u) ∈ points V
      rw [cs.pos u hus, exp_shL (exp_tn M)]; exact hsV u hus
    · have h1 := (hX.mem u hu).2 (hs1 ▸ hus)
      rw [closure_shL] at h1
      obtain ⟨w, hw1, hw2⟩ := h1
      show cexp (b'.pos u) ∈ points V
      rw [← hw2]
      show cexp (w - tn M) ∈ _
      rw [exp_shL (exp_tn M)]
      exact hU ((closure_physical hK).2 ▸ mem_image_of_mem _ hw1)
  have hbt : b.pos t = unpack l.exit := by
    have h1 : b'.pos t = unpack l.exit - tn M := by
      refine pk_injective (OnePoint.coe_injective ?_)
      exact hX.exit.symm
    rw [ct.pos t le_rfl] at h1
    exact sub_left_injective h1
  -- the crossing in the domain
  have hX' : Cross l (up b' (tn M)).pos S S' := by
    refine ⟨hX.hS, hX.hS', hX.lt, ?_, ?_, fun u hu => ?_, ?_⟩
    · show l.entry = pt (pk (b'.pos (N29_5Fin.lt S) + tn M))
      rw [← hs1, cs.pos s le_rfl, sub_add_cancel, hbs]; exact hen
    · show l.exit = pt (pk (b'.pos t + tn M))
      rw [ct.pos t le_rfl, sub_add_cancel, hbt]; exact hex
    · rw [← hX.mem u hu, closure_shL]
      show b'.pos u + tn M ∈ _ ↔ _
      constructor
      · exact fun h => ⟨_, h, add_sub_cancel_right _ _⟩
      · rintro ⟨w, hw1, hw2⟩
        have : b'.pos u + tn M = w := by rw [← hw2]; exact sub_add_cancel _ _
        rw [this]; exact hw1
    · obtain ⟨u, hu, hud⟩ := hX.inner
      exact ⟨u, hu, hud⟩
  obtain ⟨hcr, htr⟩ := cross_stopped hv hK (properLine_add tw.line (tn M)) hX'
  rw [← htdef, ← ct.packed] at hcr htr
  refine ⟨t, ct.dom t le_rfl, hst, ?_, hcr, ?_⟩
  · rw [packed_eq, hbt]; exact hex.symm
  · rw [htr, hfield, ← tw.graph _ hbased ((scaled_shL (exp_tn M)).2 hsc)]
    refine Eq.trans ?_ htrav.symm
    refine N5_2.ofFun_congr fun u hu => ?_
    have h2 : S + (S' - S) * u ∈ Ioo (0 : ℝ) 1 := by
      have := sub_pos.2 hX.lt
      exact ⟨hX.hS.1.trans_le (by nlinarith [hu.1]), lt_of_le_of_lt (by nlinarith [hu.2]) hX.hS'.2⟩
    show InverseOn l.chart (closure half) (pt (lineArc _ _)) =
      InverseOn (shL l (tn M)).chart (closure half) (pt (lineArc _ _))
    rw [lineArc_mid h2, lineArc_mid h2, ← inverse_shL hv hK]
    show InverseOn (shL l (tn M)).chart (closure half) (pt (pk (b'.pos _ + tn M - tn M))) = _
    rw [add_sub_cancel_right]

end Twin

/-- **The clause of node 29.8 on proper domains from the plane.** -/
theorem lens_graph
    (hx : ∀ T ∈ (Passage.logLine (around U 0) x p θ 0).I, ∃ K ⊆ points U, IsCompact K ∧
      ∀ u ≤ T, cexp ((Passage.logLine (around U 0) x p θ 0).pos u) ∈ K)
    (hy : ∀ T ∈ (Passage.logLine (around U 0) y p φ 0).I, ∃ K ⊆ points U, IsCompact K ∧
      ∀ u ≤ T, cexp ((Passage.logLine (around U 0) y p φ 0).pos u) ∈ K)
    (htw : ∀ K ⊆ points U, IsCompact K → ∃ V : Window, K ⊆ points V ∧ ∃ e B g M, Twin p θ φ h x y V e B g M) :
    properLensGraph p θ φ h x y := by
  intro l ⟨hv, hK, hU, hinj, T, hT, hw, hd⟩
  obtain ⟨Kx, hKx, hKxc, hKxm⟩ := hx T hT.1
  obtain ⟨hphc, -⟩ := closure_physical hK
  refine ⟨?_, fun hsc hcal s hs hse => ?_⟩
  · obtain ⟨V, hV, e, B, g, M, tw⟩ := htw _ (union_subset hU hKx) (hphc.union hKxc)
    exact tw.exists_lens hv hK hU hinj hT hw hd fun u hu => hV (Or.inr (hKxm u hu))
  · obtain ⟨Ky, hKy, hKyc, hKym⟩ := hy s hs
    obtain ⟨V, hV, e, B, g, M, tw⟩ := htw _ (union_subset (union_subset hU hKx) hKy) ((hphc.union hKxc).union hKyc)
    exact tw.crossing hv hK (fun z hz => hV (Or.inl (Or.inl hz))) hT.1 hw hd
      (fun u hu => hV (Or.inl (Or.inr (hKxm u hu)))) hsc hcal hs (fun u hu => hV (Or.inr (hKym u hu))) hse

end IGBlueprint.Lib.N29_8Prop
