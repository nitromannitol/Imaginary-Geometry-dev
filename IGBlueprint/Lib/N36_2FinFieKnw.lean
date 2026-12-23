import IGBlueprint.Lib.N36_2FinFieKer
import IGBlueprint.Lib.N36_2FinFieGeo
import IGBlueprint.Lib.N34_5FinPrjRec
import IGBlueprint.Lib.N32_3Fin

/-!
# Node 36.2, step `FieldStep`: what is known off the disk

`Bw`, `Aw`: the disk at the mark (empty if the target is before the mark), and the rest of the complement of the two rays.
`ev_known`: an event which depends on rays from seeds off the disk only is known from the walls and the field off the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N36_2Fin.Fie

open IGBlueprint IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N31_7Fin (tr)
open IGBlueprint.Lib.N30_4Fin (Recovers.trans Recovers.pair)
open IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N34_5Fin hiding off
open IGBlueprint.Lib.N34_5FinPrj

variable {k : ℝ} {u : ℂ} {q : ℕ → ℂ} {L R : ℕ → PlaneField → Ray} {F : WPField (sd k).r → PlaneRay}

/-- A component is closed in the open set. -/
theorem comp_closed {V U : Set ℂ} (h : IsComp V U) {p : ℂ} (hp : p ∈ V) (hc : p ∈ closure U) : p ∈ U := by
  obtain ⟨x, hx, rfl⟩ := h
  have h1 : IsPreconnected (insert p (connectedComponentIn V x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hc subset_closure)
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
    (insert_subset hp (connectedComponentIn_subset _ _)) (mem_insert _ _)

/-- The disk at the mark, and the empty set if the target is before the mark. -/
def Bw (k : ℝ) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : Window :=
  if h ∈ act k u q j then dsk k u q L R j h else ⊥

/-- The complement of the two rays. -/
def Ow (F : WPField (sd k).r → PlaneRay) (q : ℕ → ℂ) (j : ℕ) (h : PlaneField) : Window :=
  off (rays F (π / 2) h) (rays F (-π / 2) h) (q j) (Fin.elim0 : Fin 0 → ℂ)

/-- The rest of the complement of the two rays. -/
def Aw (F : WPField (sd k).r → PlaneRay) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) : Window :=
  Ow F q j h ⊓ winA (Bw k u q L R j h)

theorem points_winA (V : Window) : points (winA V) = (closure (points V))ᶜ := isClosed_closure.isOpen_compl.interior_eq

/-- What holds almost surely at the mark `j`. -/
structure Ok (k : ℝ) (F : WPField (sd k).r → PlaneRay) (u : ℂ) (q : ℕ → ℂ) (L R : ℕ → PlaneField → Ray) (j : ℕ) (h : PlaneField) :
    Prop where
  good : N32_3Fin.Good k F (q j) (L j) (R j) h
  blk : h ∈ act k u q j → Blk (ctr k h) (q j) (len k u q L R j h)

theorem ok_ae (B : Base k u q L R) (hF : PlaneVersion (sd k) F) (j : ℕ) : ∀ᵐ h ∂plaw (sd k), Ok k F u q L R j h := by
  filter_upwards [good_ae B.flow hF (B.left j).2 (B.right j).2, B.geo] with h g G
  exact ⟨g, fun ha => blk_of G (mark_lens B.sites G ha).1⟩

variable {j : ℕ} {h : PlaneField}

theorem Ok.not_mem (O : Ok k F u q L R j h) (ha : h ∈ act k u q j) : q j ∉ points (dsk k u q L R j h) := fun hm => by
  obtain ⟨x, -, hC⟩ := (O.blk ha).comp
  have h1 : q j ∈ points ((ctr k h).openSide (q j) .right) := connectedComponentIn_subset _ _ (hC ▸ hm)
  have h2 := after O.good.world (dy_sub _) O.good.full Good.mem_z (t := (ctr k h).through (q j))
    (by rw [O.good.full.thru.val _ Good.mem_z]; exact h1)
  exact lt_irrefl _ h2

/-- The two parts. -/
theorem Ok.parts (O : Ok k F u q L R j h) : Parts (Ow F q j h) (Aw F u q L R j h) (Bw k u q L R j h) := by
  have h0 := O.good.parts sideStep (Fin.elim0 : Fin 0 → ℂ) .right
  have hA : points (Aw F u q L R j h) = points (Ow F q j h) ∩ (closure (points (Bw k u q L R j h)))ᶜ := by
    rw [← points_winA]; rfl
  by_cases ha : h ∈ act k u q j
  · have hB : Bw k u q L R j h = dsk k u q L R j h := ite_eq_left ha
    have hC : IsComp (points ((ctr k h).openSide (q j) .right)) (points (dsk k u q L R j h)) := (O.blk ha).comp
    have hs : points (dsk k u q L R j h) ⊆ points ((ctr k h).openSide (q j) .right) := by
      obtain ⟨x, -, h1⟩ := hC; exact h1 ▸ connectedComponentIn_subset _ _
    have hsO : points (dsk k u q L R j h) ⊆ points (Ow F q j h) := hs.trans (subset_union_left.trans h0.1.symm.subset)
    unfold Parts
    rw [hA, hB]
    refine ⟨Subset.antisymm (fun p hp => ?_) (union_subset inter_subset_left hsO), ?_⟩
    · by_cases hc : p ∈ closure (points (dsk k u q L R j h))
      · refine Or.inr ?_
        rcases h0.1.subset hp with h1 | h1
        · exact comp_closed hC h1 hc
        · exact absurd hc fun hc => (h0.2.mono_left hs).closure_left ((ctr k h).openSide (q j) .left).isOpen |>.le_bot ⟨hc, h1⟩
      · exact Or.inl ⟨hp, hc⟩
    · exact disjoint_left.2 fun p hp hp' => hp.2 (subset_closure hp')
  · have hB : Bw k u q L R j h = ⊥ := ite_eq_right ha
    have he : points (⊥ : Window) = ∅ := rfl
    unfold Parts
    rw [hA, hB, he, closure_empty, compl_empty, inter_univ, union_empty]
    exact ⟨rfl, disjoint_empty _⟩

/-! ### Reading from the walls -/

theorem act_read (B : Base k u q L R) (hF : PlaneVersion (sd k) F) (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e)
    (j : ℕ) : Recovers (plaw (sd k)) (wal L R j) (fun h => decide (h ∈ act k u q j)) ∧
      Recovers (plaw (sd k)) (wal L R j) (Bw k u q L R j) ∧ Recovers (plaw (sd k)) (wal L R j) (Aw F u q L R j) := by
  have hP := isProb_plaw (good B.flow)
  obtain ⟨α, β, M, O, -, hβ, Hy, hv⟩ := prep B hf j
  have hZ : AEMeasurable (wal L R j) (plaw (sd k)) := Hy.readA.1
  have h1 := (known_iff_recovers hZ).1 Hy.known
  have tr : ∀ {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : PlaneField → X} {g : X → Y}, Recovers (plaw (sd k)) (wal L R j) f →
      Measurable g → Recovers (plaw (sd k)) (wal L R j) (fun h => g (f h)) := fun {X Y _ _ f g} a hg => by
    obtain ⟨a0, a, ha, hae⟩ := a
    exact ⟨a0, g ∘ a, hg.comp ha, hae.mono fun x hx => congrArg g hx⟩
  have h2 : Recovers (plaw (sd k)) (wal L R j) (Bw k u q L R j) := by
    have h3 := tr (g := fun p : Window × Bool => if p.2 = true then p.1 else ⊥)
      (Recovers.pair (⟨hZ, β, hβ, ae_of_all _ fun _ => rfl⟩ : Recovers (plaw (sd k)) (wal L R j) fun h => β (wal L R j h)) h1)
      (Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_fst measurable_const)
    refine recovers_ae h3 (EventuallyEq.refl _ _) ?_
    filter_upwards [hv] with h h4
    by_cases ha : h ∈ act k u q j
    · show (if decide (h ∈ act k u q j) = true then _ else _) = _
      rw [ite_eq_left (decide_eq_true ha), (h4 ha).1]; exact (ite_eq_left ha).symm
    · show (if decide (h ∈ act k u q j) = true then _ else _) = _
      rw [ite_eq_right (by simpa using ha)]; exact (ite_eq_right ha).symm
  obtain ⟨M', hM', -⟩ := ker_two B.flow hF (B.left j).2 (B.right j).2 kernelStep
  have h4 : Recovers (plaw (sd k)) (wal L R j) (Ow F q j) := hM'.dom
  exact ⟨h1, h2, tr (g := fun p : Window × Window => p.1 ⊓ winA p.2) (Recovers.pair h4 h2)
    (N2_3.measurable_inf_window.comp (measurable_fst.prodMk (meas_winA.comp measurable_snd)))⟩

/-! ### The events -/

/-- **An event which depends on rays from seeds off the disk only** is known from the walls and the field off the disk. -/
theorem ev_known (B : Base k u q L R) (hF : PlaneVersion (sd k) F)
    (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) {n : ℕ} (w : Fin n → ℂ) (θ : Fin n → ℝ)
    (hθ : ∀ i, θ i = π / 2 ∨ θ i = -π / 2) {E₁ E₀ : Set PlaneField} (hE₁ : NullMeasurableSet E₁ (plaw (sd k)))
    (hd : ∀ h h', Ok k F u q L R j h → Ok k F u q L R j h' →
      (∀ i, ray F (ang θ i) (pts (q j) w i) h = ray F (ang θ i) (pts (q j) w i) h') → (h ∈ E₁ ↔ h' ∈ E₁))
    (hE₀ : Known (plaw (sd k)) (readSigma (plaw (sd k)) (wal L R j)) E₀)
    (hw : ∀ᵐ h ∂plaw (sd k), h ∈ E₀ → h ∈ act k u q j ∧ ∀ i, w i ∈ seeds (q j) ∧ w i ∉ points (dsk k u q L R j h)) :
    Known (plaw (sd k)) (readSigma (plaw (sd k)) (Seen (wal L R j) (Aw F u q L R j) (sec k L j))) (E₁ ∩ E₀) := by
  have hk := B.flow
  have hP := isProb_plaw (good hk)
  have hstd : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have hO := ok_ae B hF j
  obtain ⟨-, hB, hA⟩ := act_read B hF hf j
  have hH : AEMeasurable (sec k L j) (plaw (sd k)) := (kernelStep hk hF (q j) (L j) (R j) (B.left j).2 (B.right j).2).1
  obtain ⟨M, hM, -⟩ := ker_two hk hF (B.left j).2 (B.right j).2 kernelStep
  obtain ⟨Y, _, Q, N, h1, h3, h4⟩ := genKer hk hF (B.left j).2 (B.right j).2 w θ
  have h1 : Recovers (plaw (sd k)) Q (wal L R j) := h1
  have hZ : AEMeasurable (wal L R j) (plaw (sd k)) := hA.1
  have r0 := (known_iff_recovers hZ).1 hE₀
  have m1 : AEMeasurable (fun h => decide (h ∈ E₁)) (plaw (sd k)) := aem_decide hE₁
  have r1 : Recovers (plaw (sd k)) Q fun h => decide (h ∈ E₁) :=
    h3.recovers measurable_id measurable_id (fun _ => rfl) (std_plaw k) m1 hO
      fun h O h' O' e => decide_eq_decide.2 (hd h h' O O' fun i => congrFun e i)
  have r2 : Recovers (plaw (sd k)) (sec k L j) fun h => decide (h ∈ E₁) :=
    recovers_std (std_plaw k) hH m1 hO fun h O h' O' e => decide_eq_decide.2 (hd h h' O O' fun i => by
      have e1 := rays_gfld (F := F) (L := L j) hk (ang θ i) h
      have e2 := rays_gfld (F := F) (L := L j) hk (ang θ i) h'
      have e3 : gfld k (L j) h = gfld k (L j) h' := e
      rw [e3] at e1
      exact (congrFun (e1.symm.trans e2) (pts (q j) w i)))
  have comb : ∀ {X : Type} [MeasurableSpace X] {T : PlaneField → X}, Recovers (plaw (sd k)) T (fun h => decide (h ∈ E₁)) →
      Recovers (plaw (sd k)) T (wal L R j) → Known (plaw (sd k)) (readSigma (plaw (sd k)) T) (E₁ ∩ E₀) := fun {X _ T} a b => by
    refine (known_iff_recovers a.1).2 ?_
    obtain ⟨a0, f, hf, hfe⟩ := Recovers.pair a (Recovers.trans b r0)
    refine ⟨a0, fun x => (f x).1 && (f x).2, (measurable_of_countable (fun p : Bool × Bool => p.1 && p.2)).comp hf, ?_⟩
    filter_upwards [hfe] with h h5
    rw [h5]
    show (decide _ && decide _) = decide _
    rw [← Bool.decide_and]; rfl
  have hZH : AEMeasurable (fun h => (wal L R j h, sec k L j h)) (plaw (sd k)) := hZ.prodMk hH
  refine N32_3FinSp.splitStep (plaw (sd k)) (wal L R j) Q (sec k L j) M N _ _ (Aw F u q L R j) (Bw k u q L R j) _ E₀ hH h1 hA hB hM h4
    (hO.mono fun h O => O.parts) (comb r1 h1)
    (comb (Recovers.trans ⟨hZH, Prod.snd, measurable_snd, ae_of_all _ fun _ => rfl⟩ r2)
      ⟨hZH, Prod.fst, measurable_fst, ae_of_all _ fun _ => rfl⟩) hE₀ (ae_of_all _ fun h h => h.2) ?_
  filter_upwards [hO, hw] with h O h5 h6
  obtain ⟨ha, h7⟩ := h5 h6
  have hBe : Bw k u q L R j h = dsk k u q L R j h := ite_eq_left ha
  have ms : ∀ {v}, v ∈ seeds (q j) → v ∉ points (dsk k u q L R j h) → ∀ θ' : ℝ, θ' = π / 2 ∨ θ' = -π / 2 →
      Disjoint (tr (pos (ray F θ' v h) v) v) (points (dsk k u q L R j h)) := fun {v} hv hvD θ' h8 => by
    have h9 := miss O.good.world (dy_sub _) O.good.full Good.mem_z (O.blk ha) hv hvD
    rcases h8 with rfl | rfl
    · exact h9.mono_left subset_union_left
    · exact h9.mono_left subset_union_right
  constructor
  · rw [hBe]
    refine (dsk k u q L R j h).isOpen.subset_interior_iff.2 fun p hp hp' => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp'
    have hz := ms Good.mem_z (O.not_mem ha)
    revert hi
    refine Fin.cases (fun hi => ?_) (fun i => Fin.cases (fun hi => ?_) (fun i hi => ?_) i) i
    · exact (hz _ (Or.inl rfl)).le_bot ⟨hi, hp⟩
    · exact (hz _ (Or.inr rfl)).le_bot ⟨hi, hp⟩
    · exact (ms (h7 i).1 (h7 i).2 _ (hθ i)).le_bot ⟨hi, hp⟩
  · refine interior_mono (compl_subset_compl.2 ?_)
    rw [iUnion_of_empty, union_empty]
    exact union_subset (subset_iUnion (fun i => tr (pos (ray F (ang θ i) (pts (q j) w i) h) (pts (q j) w i)) (pts (q j) w i)) 0)
      (subset_iUnion (fun i => tr (pos (ray F (ang θ i) (pts (q j) w i) h) (pts (q j) w i)) (pts (q j) w i)) 1)

/-! ### The field off the disk -/

/-- A smaller part of a patch. -/
def cutQ (p : Patch × Window) : Patch := ⟨p.2 ⊓ p.1.dom, restrictField (p.2 ⊓ p.1.dom) p.1.h⟩

theorem meas_cutQ : Measurable cutQ := by
  have h1 : Measurable fun p : Patch × Window => p.2 ⊓ p.1.dom :=
    N2_3.measurable_inf_window.comp (measurable_snd.prodMk (N2_3.measurable_patch_dom.comp measurable_fst))
  refine N2_3.measurable_patch_iff.2 ⟨h1, fun φ => ?_⟩
  have e : (fun p => (cutQ p).read φ) = fun p : Patch × Window =>
      if tsupport (φ : ℂ → ℝ) ⊆ points (p.2 ⊓ p.1.dom) then p.1.read φ else 0 := by
    funext p
    by_cases h : tsupport (φ : ℂ → ℝ) ⊆ points (p.2 ⊓ p.1.dom)
    · rw [ite_eq_left h]
      refine (N30_4FinFld.read_cut inf_le_right p.1.h φ h).trans ?_
      exact (ite_eq_left (h.trans inter_subset_right)).symm
    · rw [ite_eq_right h]; exact ite_eq_right h
  rw [e]
  exact Measurable.ite (h1 (N2_3.measurableSet_subset_window φ.hasCompactSupport.isCompact))
    ((N2_3.measurable_patch_read φ).comp measurable_fst) measurable_const

theorem cutQ_eq {A V : Window} (h : A ≤ V) (T : PlaneField) : cutQ (⟨V, restrictField V T⟩, A) = ⟨A, restrictField A T⟩ := by
  have e : A ⊓ V = A := inf_eq_left.2 h
  show (⟨A ⊓ V, restrictField (A ⊓ V) (restrictField V T)⟩ : Patch) = _
  rw [e, N28_2Fin.restrict_restrict h le_top]

/-- The walls and the field off the disk give the field on the rest of the complement of the rays. -/
theorem seen_read (B : Base k u q L R) (hF : PlaneVersion (sd k) F)
    (hf : ∀ᵐ h ∂plaw (sd k), ∃ e, Fine k u q (L · h) (R · h) (ctr k h) e) (j : ℕ) :
    Recovers (lawAt k u q j) (fun h => (wal L R j h, pst k q j h, N34_5Fin.off k u q L R j h))
      (Seen (wal L R j) (Aw F u q L R j) (sec k L j)) := by
  obtain ⟨-, -, -, a, ha, hae⟩ := act_read B hF hf j
  have hG := (B.cells j u).2.2
  rw [← lawAt_eq B j] at hG
  refine ⟨hG.1, fun x => (x.1, cutQ (x.2.2, a x.1)), measurable_fst.prodMk (meas_cutQ.comp
    (measurable_snd.snd.prodMk (ha.comp measurable_fst))), ?_⟩
  filter_upwards [mem_act_ae B j, (law_ac j).ae_le hae] with h h1 h2
  refine Prod.ext rfl ?_
  show cutQ (N34_5Fin.off k u q L R j h, a (wal L R j h)) = _
  rw [h2]
  refine cutQ_eq (V := winA (dsk k u q L R j h)) ?_ _
  have h3 : Bw k u q L R j h = dsk k u q L R j h := ite_eq_left h1
  exact h3 ▸ (inf_le_right : Aw F u q L R j h ≤ winA (Bw k u q L R j h))

end IGBlueprint.Lib.N36_2Fin.Fie
