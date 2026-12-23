import IGBlueprint.Lib.N40_4FinLbd

/-!
# Node 40.4: conditioning on the own record

`own_green`: on the event of `i` right pieces before the time `q` the residual of the held run stays Green when the own record is given.
`hold_of_fib`: a held path is found on the fibres of the own record.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N29_7Fin (Fine)
open IGBlueprint.Lib.N42_4Fin (Fair ins sta crs_of Crs)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i : ℕ} {μ : Measure PlaneField} {b : Eh} {D : ℕ → ℚ → PlaneField → PlaneField}
  {T : ℕ → OwnTest} {C : Type} [MeasurableSpace C] [StandardBorelSpace C] {R : PlaneField → C} {ν : C → Measure PlaneField} {h : PlaneField}

theorem Arv.live (A : Arv u p l T i h) : (own u p l h T i).done = false := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rfl
  · exact ((A.rc i le_rfl).resolve_left hi.ne').1

theorem Lb.gd (L : Lb u p d l μ n b D) (hT : ∀ i, (T i).valid) : ∀ᵐ h ∂μ, Gd u p d l T h ∧ before u p l h = n ∧ beforeGap u p l h = b := by
  filter_upwards [L.fb.nic, L.fb.bef, L.fb.fair hT, L.fine, L.bg] with h a1 a2 a3 a4 a5
  exact ⟨⟨a1, by rw [a2]; exact a3, a4⟩, a2, a5⟩

/-- **The residual of the held run, given the own record.** -/
theorem own_green (L : Lb u p d l μ n b D) (hT : ∀ i, (T i).valid) (hQ : ∀ᵐ h ∂μ, ∀ j < i, Arv u p l T j h → Held u p l h T j)
    (hR : Measurable R) (hν : Given μ R id ν) {γ : WordLog → C}
    (hγ : ∀ᵐ h ∂μ, l.field p 0 h ∈ Alv p.q (ins u T n) i → R h = γ ((sta p.q (ins u T n) (l.field p 0 h) i).record.map evt)) (q : ℚ)
    (hE : Erl (n + i) q b) : ∀ᵐ r ∂μ.map R, (∀ᵐ h ∂ν r, h ∈ {h | Arv u p l T i h ∧ ∀ j < i, chT u p h (n + j) < q}) →
      GreenGiven (ν r) (readSigma (ν r) fun h => (codL (cut u (n + i)) p q h, h - D (n + i) q h)) (D (n + i) q) (fun _ => 0)
        (offH (cut u (n + i)) p d q) := by
  have := L.prob
  refine green_step hR.aemeasurable hν (L.mc _ _) (L.mD _ _) ((L.ofd (n + i) q).mono fun h ⟨a, b, O⟩ => O.hol) (L.green _ q hE)
    (arv_cut L.fb hT i q) ((L.gd hT).and (hQ.and hγ)) ?_
  rintro h h' ⟨⟨G, g1, g2⟩, q1, r1⟩ ⟨⟨G', g1', g2'⟩, q2, r2⟩ ⟨A, hσ⟩ e
  have hA := agr_of_cod (G.nic.good _) (G'.nic.good _) e
  have hb : beforeGap u p l h = beforeGap u p l h' := g2.trans g2'.symm
  subst g1
  obtain ⟨A', E⟩ := det_ray L.fb.plan hT L.fb.lens G G' hb q2 A hA hσ
  refine ⟨⟨A', fun j hj => ?_⟩, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    rw [(ray_times L.fb.plan L.fb.lens G.nic G'.nic hb A.le hA (hσ m (Nat.lt_succ_self m))).2.1 j (by omega)]
    exact hσ j hj
  · have e1 := r1 A.live
    have e2 := r2 (by have := A'.live; rw [own_sta, g1'] at this; exact this)
    have e3 := E.record
    rw [own_sta, own_sta, g1'] at e3
    rw [e1, e2, e3]

/-- The held path is right. -/
def Hd (u : StrictPlan) (p : Seed) (l : Lens) (T : ℕ → OwnTest) (n i : ℕ) (h : PlaneField) : Prop :=
  ((sta p.q (ins u T n) (l.field p 0 h) i).step p.q (hold (u.angle (n + i)))).past.map l.chart =
    (line (cut u (n + i)) p h).packedLine.between l.entry l.exit

theorem hd_iff (hv : l.valid) (N : Nic u p d l h) (hF : Fair p.q (ins u T (before u p l h)) (l.field p 0 h))
    (hr : l.field p 0 h ∈ Rns p.q (ins u T (before u p l h)) i) : Held u p l h T i ↔ Hd u p l T (before u p l h) i h := by
  obtain ⟨S₁, R', C'⟩ := crs_of hv (N.btw (before u p l h + i)).hb (N.crs (before u p l h + i))
  have hsub' : ((line (cut u (before u p l h + i)) p h).packedLine.between l.entry l.exit).trace ⊆ closure l.room := by
    rw [C'.exit]; exact piece_sub (N.btw _).hb C' ⟨C'.lt, le_rfl⟩
  have h1 := back_eq hv (held_sub (hF.sound hr.1) hr) hsub'
  exact ⟨fun h => h1.1 h.2, fun h => ⟨hold_done _ _ _, h1.2 h⟩⟩

/-- **The held path, from the fibres.** -/
theorem hold_of_fib [IsProbabilityMeasure μ] (F : Fb u p d l μ n) (hT : ∀ i, (T i).valid) (hν : Given μ R id ν)
    (H : ∀ᵐ r ∂μ.map R, ∀ᵐ h ∂ν r, Arv u p l T i h → l.field p 0 h ∈ Rns p.q (ins u T n) i ∧ Held u p l h T i) :
    ∀ᵐ h ∂μ, Arv u p l T i h → Held u p l h T i := by
  have hD := F.map_eq (i := i) hT (held_aem F.flow (ins_ok F.plan hT n) i) (fun g h1 h2 => held_sub (h1.sound h2.1) h2) (F.bm.crv (n + i))
    (aemeasurable_const (b := l.entry)) (aemeasurable_const (b := l.exit))
  obtain ⟨B, hB, hm, he⟩ := ((arv_null F hT i).diff hD).exists_measurable_subset_ae_eq
  have h1 := hν.2.2.2.2 univ B MeasurableSet.univ hm
  have h2 : ∀ᵐ r ∂μ.map R, ν r B = 0 := by
    filter_upwards [H, fib_ae hν F.nic, fib_ae hν (F.fair hT), fib_ae hν F.bef] with r a1 a2 a3 a4
    refine measure_mono_null hB (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [a1, a2, a3, a4] with h b1 b2 b3 b4 ⟨c1, c2⟩
    subst b4
    obtain ⟨e1, e2⟩ := b1 c1
    exact c2 ⟨(hd_iff F.lens b2 b3 e1).1 e2, e1⟩
  have h3 : μ B = 0 := by
    have h4 : {ω | R ω ∈ univ ∧ id ω ∈ B} = B := by ext ω; simp
    rw [h4] at h1
    rw [h1, preimage_univ, Measure.restrict_univ]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    exact ae_of_ae_map hν.1 h2
  have h5 := (measure_congr he).symm.trans h3
  have h6 := measure_eq_zero_iff_ae_notMem.1 h5
  filter_upwards [h6, F.nic, F.fair hT, F.bef] with h b1 b2 b3 b4 A
  subst b4
  have h7 := not_not.1 fun h => b1 ⟨A, h⟩
  exact (hd_iff F.lens b2 b3 h7.2).2 h7.1

end IGBlueprint.Lib.N40_4Fin
