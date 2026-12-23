import IGBlueprint.Lib.N53_1FinKStr
import IGBlueprint.Lib.N53_1FinKLau

/-!
# Node 53.1: the curves of the half-plane and of the plane in a small disk of the cell

`str_part`: like `str_chart`, but the field of the half-plane is the field of the plane only on a part `D` of the half-plane. The new stretches of the curves of the plane inside the
image of `D` are pieces of the images of the curves of a dense list. `ini_part`: a curve of the plane from the image of the label is the image of a beginning of the curves of the label.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N43_1Fin (Basis Pair codeO ratW ratW_basis pullW ChartOk ae_chart ae_codes half_greenian New contOn_atInfinity injOn_atInfinity Conf)
open IGBlueprint.Lib.N28_4Fin (plaw sd good)
open IGBlueprint.Lib.N47_2Fin.Pie (cds Ix)
open IGBlueprint.Lib.N36_2Fin (ang exists_version Wp)

variable {k : ℝ} {m : ℂ → ℝ} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ}

/-- The field `g` is on `D` the field `h` in the chart `F`. -/
def Part (k : ℝ) (D : Window) (F : ℂ → ℂ) (A : ℂ → ℝ) (g : HField) (h : PlaneField) : Prop :=
  ∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D → restrictField O g = pullAdd O F (fun v => -chi k * A v) h

/-- **The curves of the plane in one disk are pieces of the curves of the list.** -/
theorem str_part (hk : flowing k) (hm : Harmonic (points hWin) m) (C : Conf D V F G A) (hD : D ≤ hWin) (hFc : ContinuousOn F H) {v : ℂ}
    {i₂ : Wp} (hvi : v ∈ points (ratW _ i₂).1) (hW : closure (points (ratW _ i₂).2) ⊆ points V) (e : Side)
    {ι : Type} [Countable ι] {q : ℕ → ℂ} (hq : denseList hWin q) {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ g ∂gffLaw hWin m, ∀ h : PlaneField, Part k D F A g h →
      Pcs (codeO (sd k) v (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h))
        fun p : Ix q w => (cds k (ang e) q w g p).map (atInfinity F) := by
  have hwu := ratW_basis (univ : Set ℂ)
  let j₂ : {l // closure (points (ratW (univ : Set ℂ) l).2) ⊆ points V} := ⟨i₂, hW⟩
  have hB := C.pull_basis hwu (subset_univ _)
  have p2 := hB.pair j₂
  have p3 : Pair (points hWin) (pullW G (ratW _) (points V) j₂) := p2.mono (p2.sub.trans hD)
  have hP := hwu.pair i₂
  have s12 : points (ratW _ i₂).1 ⊆ points (ratW _ i₂).2 := subset_closure.trans hP.ins.2
  have s2 : points (ratW _ i₂).2 ⊆ points V := subset_closure.trans j₂.2
  have e1 : points (pullW G (ratW _) (points V) j₂).1 = G '' points (ratW _ i₂).1 := C.homeo.symm.points_imW (s12.trans s2)
  have hz : G v ∈ points (pullW G (ratW _) (points V) j₂).1 := by rw [e1]; exact mem_image_of_mem _ hvi
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have f1 := ae_codes hk (N47_2Fin.Pie.shortHelpers hk) (exists_version hk) hHG hHt hHc hm (ang e) p3 hz hq hw
  have f2 : ∀ᵐ g ∂gffLaw hWin m, ∀ (U : Window) (h : Fld U), V ≤ U →
      (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D →
        restrictField O g = pullAdd O F (fun v => -chi k * A v) h) →
      ChartOk k (ang e * (Seed.flow k 0 0).σ) D V F G (fun _ => v) id (ratW (univ : Set ℂ)) g h :=
    ae_chart hk (exists_version hk) C hHG hHt hHc hD hm (ang e) hwu (subset_univ _)
  have f3 : ∀ᵐ g ∂gffLaw hWin m, ∀ p : Ix q w, (cds k (ang e) q w g p).trace ⊆ pt '' closure (points (w p.1.2).1) :=
    ae_all_iff.2 fun p => N43_1Fin.ae_trace hk (exists_version hk) hHG hHt hHc hm (ang e) (hw.pair p.1.2) p.2
  filter_upwards [f1, f2, f3] with g g1 g2 g3 h hh
  have hch := g2 ⊤ h le_top hh
  have heq := hch.eq 0 j₂ hvi
  have htr := hch.tr 0 j₂ hvi
  have hcF := contOn_atInfinity N29_7Fin.H_open hFc
  have hcD := contOn_atInfinity D.isOpen C.fd.continuousOn
  have hRH : ∀ p : Ix q w, (cds k (ang e) q w g p).trace ⊆ pt '' H := fun p =>
    (g3 p).trans (image_mono ((hw.pair p.1.2).ins.2.trans (subset_closure.trans (hw.pair p.1.2).sub)))
  intro r a b hr hra hab hb hN
  have heq' : (codeO (.flow k 0 0) (G v) (ang e * (Seed.flow k 0 0).σ) (pullW G (ratW _) (points V) j₂).1 (pullW G (ratW _) (points V) j₂).2
      (restrictField (pullW G (ratW _) (points V) j₂).2 g)).map (atInfinity F) =
        codeO (sd k) v (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h) := heq
  rw [← heq'] at hN ⊢
  exact hit_sub (Φ := atInfinity F) (R := fun p : Ix q w => cds k (ang e) q w g p) (S := closure (points (pullW G (ratW _) (points V) j₂).2))
    (hcD.mono (htr.trans (image_mono p2.sub))) ((injOn_atInfinity C.bij.injOn).mono (htr.trans (image_mono p2.sub)))
    (fun p => hcF.mono (hRH p)) htr (fun t t' h0 h1 h2 h3 O hO h4 => by
      have hsub : ((codeO (.flow k 0 0) (G v) (ang e * (Seed.flow k 0 0).σ) (pullW G (ratW _) (points V) j₂).1 (pullW G (ratW _) (points V) j₂).2
          (restrictField (pullW G (ratW _) (points V) j₂).2 g)).part t t').trace ⊆ pt '' points hWin := by
        rw [N15_1.trace_part _ h0.le h1.le h2]
        exact (image_mono (Icc_subset_Icc h0.le h2)).trans (htr.trans (image_mono p3.sub))
      obtain ⟨j, l', a1, a2, a3⟩ := g1 _ rfl t t' h0 h1 h2 h3 O (points hWin) hO hWin.isOpen h4 hsub subset_rfl
      exact ⟨⟨(j, l'), a1⟩, a3⟩) hr hra hab hb hN

/-- **The curves of the label begin with the curve of the plane.** -/
theorem ini_part (hk : flowing k) (hm : Harmonic (points hWin) m) (C : Conf D V F G A) (hD : D ≤ hWin) {v x : ℂ} (hx : x ∈ points D) (hxv : F x = v)
    {i₂ : Wp} (hvi : v ∈ points (ratW _ i₂).1) (hW : closure (points (ratW _ i₂).2) ⊆ points V) (e : Side)
    {ι : Type} [Countable ι] {q : ℕ → ℂ} {w : ι → Window × Window} (hw : Basis (points hWin) w) :
    ∀ᵐ g ∂gffLaw hWin m, ∀ h : PlaneField, Part k D F A g h → ∀ p : Ix q w, q p.1.1 = x → D ≤ (w p.1.2).1 →
      ∃ C₀ : Curve, C₀.Prefix (cds k (ang e) q w g p) ∧ C₀.trace ⊆ pt '' points D ∧
        C₀.map (atInfinity F) = codeO (sd k) v (ang e * (sd k).σ) (ratW _ i₂).1 (ratW _ i₂).2 (restrictField (ratW _ i₂).2 h) := by
  have hwu := ratW_basis (univ : Set ℂ)
  let j₂ : {l // closure (points (ratW (univ : Set ℂ) l).2) ⊆ points V} := ⟨i₂, hW⟩
  have hB := C.pull_basis hwu (subset_univ _)
  have p2 := hB.pair j₂
  have p3 : Pair (points hWin) (pullW G (ratW _) (points V) j₂) := p2.mono (p2.sub.trans hD)
  have hP := hwu.pair i₂
  have s12 : points (ratW _ i₂).1 ⊆ points (ratW _ i₂).2 := subset_closure.trans hP.ins.2
  have s2 : points (ratW _ i₂).2 ⊆ points V := subset_closure.trans j₂.2
  have e1 : points (pullW G (ratW _) (points V) j₂).1 = G '' points (ratW _ i₂).1 := C.homeo.symm.points_imW (s12.trans s2)
  have hz : G v ∈ points (pullW G (ratW _) (points V) j₂).1 := by rw [e1]; exact mem_image_of_mem _ hvi
  have hGv : G v = x := by rw [← hxv]; exact C.inv.1 hx
  obtain ⟨hHG, hHt, hHc, -⟩ := half_greenian
  have f2 : ∀ᵐ g ∂gffLaw hWin m, ∀ (U : Window) (h : Fld U), V ≤ U →
      (∀ O : Window, IsCompact (closure (points O)) → closure (points O) ⊆ points D →
        restrictField O g = pullAdd O F (fun v => -chi k * A v) h) →
      ChartOk k (ang e * (Seed.flow k 0 0).σ) D V F G (fun _ => v) id (ratW (univ : Set ℂ)) g h :=
    ae_chart hk (exists_version hk) C hHG hHt hHc hD hm (ang e) hwu (subset_univ _)
  have f3 : ∀ᵐ g ∂gffLaw hWin m, ∀ p : Ix q w, q p.1.1 = x → D ≤ (w p.1.2).1 →
      (codeO (sd k) x (ang e * (sd k).σ) (pullW G (ratW _) (points V) j₂).1 (pullW G (ratW _) (points V) j₂).2
        (restrictField (pullW G (ratW _) (points V) j₂).2 g)).Prefix (cds k (ang e) q w g p) := by
    refine ae_all_iff.2 fun p => ?_
    by_cases h1 : q p.1.1 = x ∧ D ≤ (w p.1.2).1
    · have h2 : (pullW G (ratW _) (points V) j₂).1 ≤ (w p.1.2).1 :=
        (subset_closure.trans (p2.ins.2.trans (subset_closure.trans p2.sub))).trans h1.2
      filter_upwards [code_prefix hk hm p3 (hw.pair p.1.2) (hGv ▸ hz) h2 (ang e)] with g hg _ _
      unfold cds; rw [h1.1]; exact hg
    · exact ae_of_all _ fun g h2 h3 => absurd ⟨h2, h3⟩ h1
  filter_upwards [f2, f3] with g g2 g3 h hh p hp hpD
  have hch := g2 ⊤ h le_top hh
  have heq := hch.eq 0 j₂ hvi
  have htr := hch.tr 0 j₂ hvi
  refine ⟨_, g3 p hp hpD, ?_, ?_⟩
  · have h1 := htr.trans (image_mono p2.sub)
    change (codeO (sd k) (G v) _ _ _ _).trace ⊆ _ at h1
    rwa [hGv] at h1
  · change (codeO (sd k) (G v) _ _ _ _).map _ = _ at heq
    rwa [hGv] at heq

end IGBlueprint.Lib.N53_1Fin
