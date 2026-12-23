import IGBlueprint.Lib.N40_4FinFbc

/-!
# Node 40.4: the held path is the crossing, by induction over the changes

`gp_of`: two good fields with the same entry history and the same own record have the same data. `lb_held`: in a fibre of the entry
history, the held path of an own state that has followed the ray is the crossing of the held ray.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.StrictPlan (run)
open IGBlueprint.Lib.N42_4Fin (sta ins Fair state_ok)

variable {p : Seed} {u : StrictPlan} {l : Lens} {d : Walls} {n i : ℕ} {T : ℕ → OwnTest} {b : Eh} {h h₀ : PlaneField}
  {D : ℕ → ℚ → PlaneField → PlaneField} {μ : Measure PlaneField}

/-- What holds for almost all fields. -/
structure Go (u : StrictPlan) (p : Seed) (d : Walls) (l : Lens) (T : ℕ → OwnTest) (n i : ℕ) (b : Eh) (h : PlaneField) : Prop where
  gd : Gd u p d l T h
  bf : before u p l h = n
  bg : beforeGap u p l h = b
  hq : ∀ j < i, Arv u p l T j h → Held u p l h T j

/-- **Two good fields with the same entry history and the same own record.** -/
theorem gp_of (hu : u.valid) (hv : l.valid) (H₀ : Go u p d l T n i b h₀) (H : Go u p d l T n i b h) (A₀ : Arv u p l T i h₀)
    (hl : l.field p 0 h ∈ Alv p.q (ins u T n) i)
    (E : Eqs (sta p.q (ins u T n) (l.field p 0 h) i) (sta p.q (ins u T n) (l.field p 0 h₀) i)) :
    Gp u p d l T n i b (fun j => chT u p h₀ (n + j)) (sta p.q (ins u T n) (l.field p 0 h₀) i) h := by
  have e₀ : ∀ j, own u p l h₀ T j = sta p.q (ins u T n) (l.field p 0 h₀) j := fun j => by rw [own_sta, H₀.bf]
  have e : ∀ j, own u p l h T j = sta p.q (ins u T n) (l.field p 0 h) j := fun j => by rw [own_sta, H.bf]
  have hb : beforeGap u p l h₀ = beforeGap u p l h := H₀.bg.trans H.bg.symm
  have hd : (own u p l h T i).done = false := by rw [e]; exact hl
  have A : Arv u p l T i h := det_rec hu hv H₀.gd H.gd hb H.hq A₀ hd (by rw [e₀, e]; exact E.record.symm)
  refine ⟨H.gd, H.bf, H.bg, A, fun j hj => ?_, by rw [e]; exact E⟩
  have F₀ := H₀.gd.fair
  have F := H.gd.fair
  rw [H₀.bf] at F₀
  rw [H.bf] at F
  have h1 := (eqs_rec F F₀ hl (by have := A₀.live; rwa [e₀] at this) E.record (j + 1) hj).1
  have h2 := (rec_times hu hv H₀.gd.nic H.gd.nic hb (lt_of_lt_of_le hj A₀.le) (lt_of_lt_of_le hj A.le) (A₀.rc _ hj) (A.rc _ hj)
    (by rw [e₀, e]; exact h1.past.symm)).1
  rw [H₀.bf] at h2
  exact h2.symm

theorem Lb.step (L : Lb u p d l μ n b D) (hT : ∀ i, (T i).valid) (hQ : ∀ᵐ h ∂μ, ∀ j < i, Arv u p l T j h → Held u p l h T j) :
    ∀ᵐ h ∂μ, Arv u p l T i h → Held u p l h T i := by
  have := L.prob
  have hu := L.fb.plan
  have hv := L.fb.lens
  have hk := L.fb.flow
  obtain ⟨a, a', Wd⟩ := L.wl
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  obtain ⟨g₀, G₀, -, -⟩ := (L.gd hT).exists
  have hY : Measurable (l.field p 0 : PlaneField → HField) := measurable_gap L.occ.1 (G₀.nic.btw 0).inj
  obtain ⟨C, mC, sC, R, γ, ν, hR, hν, hγ, hO⟩ := own_law hk (ins_ok hu hT n) i hY L.fb.law.2
  refine hold_of_fib L.fb hT hν ?_
  have hgo : ∀ᵐ h ∂μ, Go u p d l T n i b h := by
    filter_upwards [L.gd hT, hQ] with h a1 a2 using ⟨a1.1, a1.2.1, a1.2.2, a2⟩
  have hgreen : ∀ᵐ r ∂μ.map R, ∀ q : ℚ, Erl (n + i) q b → (∀ᵐ h ∂ν r, h ∈ {h | Arv u p l T i h ∧ ∀ j < i, chT u p h (n + j) < q}) →
      GreenGiven (ν r) (readSigma (ν r) fun h => (codL (cut u (n + i)) p q h, h - D (n + i) q h)) (D (n + i) q) (fun _ => 0)
        (offH (cut u (n + i)) p d q) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hE : Erl (n + i) q b
    · exact (own_green L hT hQ hR hν hγ q hE).mono fun r h _ => h
    · exact ae_of_all _ fun r h => absurd h hE
  have hfair : ∀ᵐ r ∂μ.map R, ∀ᵐ g ∂(ν r).map (l.field p 0), Fair p.q (ins u T n) g := by
    have h1 := state_ok hk (ins_ok hu hT n)
    rw [← L.fb.law.2] at h1
    obtain ⟨M, hM, hMm, hMc⟩ := h1.exists_measurable_mem
    filter_upwards [fib_ae hν (ae_of_ae_map L.fb.law.1 (show ∀ᵐ g ∂μ.map (l.field p 0), g ∈ M from hM))] with r hr
    exact ((ae_map_iff hY.aemeasurable hMm).2 hr).mono hMc
  filter_upwards [hν.2.2.2.1, fib_ae hν hgo, fib_ae hν hO, fib_code hν measurable_id, hgreen, hfair,
    ae_all_iff.2 fun q : ℚ => fib_aem hν (L.mD (n + i) q), ae_all_iff.2 fun q : ℚ => fib_aem hν (L.mc (n + i) q),
    ae_all_iff.2 fun q : ℚ => fib_ae hν (L.harm (n + i) q), ae_all_iff.2 fun q : ℚ => fib_ae hν (L.side (n + i) q),
    ae_all_iff.2 fun q : ℚ => fib_ae hν (L.ofd (n + i) q)] with r hp a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  by_cases hA : ∀ᵐ h ∂ν r, ¬ Arv u p l T i h
  · exact hA.mono fun h h1 h2 => absurd h2 h1
  obtain ⟨h₀, A₀, H₀, O₀, hr₀⟩ := ((not_eventually.1 hA).and_eventually (a1.and (a2.and a3))).exists
  have A₀ := not_not.1 A₀
  have hr₀ : R h₀ = r := hr₀
  have hl₀ : l.field p 0 h₀ ∈ Alv p.q (ins u T n) i := by
    have := A₀.live
    rwa [own_sta, H₀.bf] at this
  rw [hr₀] at O₀
  have O := O₀.2 hl₀
  have hgp : ∀ᵐ h ∂ν r, Gp u p d l T n i b (fun j => chT u p h₀ (n + j)) (sta p.q (ins u T n) (l.field p 0 h₀) i) h := by
    filter_upwards [a1, ae_of_ae_map hY.aemeasurable O.same] with h b1 b2 using gp_of hu hv H₀ b1 A₀ b2.1 b2.2
  have F : Fbo u p d l T n i b (fun j => chT u p h₀ (n + j)) (sta p.q (ins u T n) (l.field p 0 h₀) i) (D (n + i)) (ν r) :=
    ⟨hgp, a5, O, a6, a7, fun q h1 h2 => a4 q h2 (hgp.mono fun h H => ⟨H.arv, fun j hj => by rw [H.tm j hj]; exact h1 j hj⟩), a8, a9, a10⟩
  exact (fib_runs_held F hu hT L.good hk L.occ Wd hY).mono fun h h1 _ => h1

/-- **In a fibre of the entry history the held path is the crossing.** -/
theorem lb_held (L : Lb u p d l μ n b D) (hT : ∀ i, (T i).valid) : ∀ᵐ h ∂μ, ∀ i, Arv u p l T i h → Held u p l h T i := by
  refine ae_all_iff.2 fun i => ?_
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    refine L.step hT (ae_all_iff.2 fun j => ?_)
    by_cases hj : j < i
    · exact (ih j hj).mono fun h h1 _ => h1
    · exact ae_of_all _ fun h h1 => absurd h1 hj

end IGBlueprint.Lib.N40_4Fin
