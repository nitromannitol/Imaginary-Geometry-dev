import IGBlueprint.Lib.N64_5FinGap

/-!
# Node 64.5: the plane theorem (the region between the bands)

`Glu`: a band `P` with a last disk and a band `W`, whose common part is a piece of the walk `σ` at the end of `P` and at the start of `W`; the walks of `J` run along
`P` and then along `W`. `Glu.exists_seam`: the hypotheses of `Seam`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N64_5Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin (mem0 mem1 run_mem prec_iff edge_free edge_times contact_of contact_on disk_closed across_open)
open IGBlueprint.Lib.N57_2Fin (disk_open disk_conn rim_of of_rim band_closed south_out jan_all)

local notation "I" => unitInterval

/-- A quantity for each side. -/
def pick (σ : Side) (x y : ℝ) (s : Side) : ℝ := if s = σ then x else y

theorem pick_self (σ : Side) (x y : ℝ) : pick σ x y σ = x := ite_eq_left rfl
theorem pick_opp (σ : Side) (x y : ℝ) : pick σ x y σ.opp = y := ite_eq_right (opp_ne σ)

structure Glu (σ : Side) (P W J : BankPair) (l' o : ℝ) (D : Chamber) (M N a : Side → ℝ) (χ ψ : Side → ℝ → ℝ) : Prop where
  lid : Lid σ P l' o D
  wW : Weak W
  cW : IsPreconnected W.closedᶜ
  subP : P.closed ⊆ closure half
  subW : W.closed ⊆ closure half
  fin : (W σ).run 1 = pole
  M1 : M σ.opp = 1
  N0 : N σ.opp = 0
  lM : l' < M σ
  M1' : M σ < 1
  N0' : 0 < N σ
  interP : (P σ).run '' Icc (M σ) 1 = P.closed ∩ W.closed
  interW : (W σ).run '' Icc 0 (N σ) = P.closed ∩ W.closed
  offO : ∀ t ∈ Ico (0 : ℝ) 1, (P σ.opp).run t ∉ W.closed
  sJ : ∀ s, (J s).Simple
  T₁ : ∀ s, Trk id (P s) 0 (M s) (J s) 0 (a s) (χ s)
  T₂ : ∀ s, Trk id (W s) (N s) 1 (J s) (a s) 1 (ψ s)

namespace Glu

variable {σ : Side} {P W J : BankPair} {l' o : ℝ} {D : Chamber} {M N a : Side → ℝ} {χ ψ : Side → ℝ → ℝ} (h : Glu σ P W J l' o D M N a χ ψ)
include h

theorem lI : l' ∈ I := ⟨h.lid.hl.1, h.lid.hl.2.le⟩
theorem oI : o ∈ I := ⟨h.lid.ho.1, h.lid.ho.2.le⟩

theorem runP {s : Side} {t : ℝ} (ht : t ∈ Icc 0 (M s)) : (J s).run (χ s t) = (P s).run t := (h.T₁ s).run t ht
theorem runW {s : Side} {t : ℝ} (ht : t ∈ Icc (N s) 1) : (J s).run (ψ s t) = (W s).run t := (h.T₂ s).run t ht

theorem oM {t : ℝ} (ht : t ∈ I) : t ∈ Icc 0 (M σ.opp) := h.M1 ▸ ht
theorem oN {t : ℝ} (ht : t ∈ I) : t ∈ Icc (N σ.opp) 1 := h.N0 ▸ ht

theorem seamPt (s : Side) : (P s).run (M s) = (W s).run (N s) := by
  rw [← h.runP (h.T₁ s).mR, ← h.runW (h.T₂ s).mL, (h.T₁ s).right, (h.T₂ s).left]

theorem startW : (W σ.opp).run 0 = (W σ).run 0 := (h.wW.start σ.opp).trans (h.wW.start σ).symm

theorem univP : P.closed ≠ univ := fun e => south_out (h.subP (e ▸ mem_univ _))
theorem univW : W.closed ≠ univ := fun e => south_out (h.subW (e ▸ mem_univ _))

theorem poleP : pole ∉ P.closed := fun h1 => by
  have h2 : pole ∈ P.closed ∩ W.closed := ⟨h1, Or.inr (rim_of (s := σ) (h.fin ▸ run_mem _ mem1))⟩
  rw [← h.interW, ← h.fin] at h2
  have := ((mem_run_Icc (h.wW.simple σ) mem0 ((h.T₂ σ).hu) mem1).1 h2).2
  exact this.not_gt (h.T₂ σ).lt

/-- The common points of the two walks. -/
theorem pairs {y₁ y₂ : ℝ} (hy₁ : y₁ ∈ Icc (N σ) 1) (hy₂ : y₂ ∈ I) (hyy : (W σ).run y₁ = (W σ.opp).run y₂)
    (hmin : ∀ r ∈ Icc (N σ) 1, (W σ).run r ∈ W.contacts → y₁ ≤ r) {t u : ℝ} (ht : t ∈ I) (hu : u ∈ I) (e : (J σ).run t = (J σ.opp).run u) :
    (∃ r ∈ Icc 0 l', ∃ r' ∈ Icc 0 o, χ σ r = t ∧ χ σ.opp r' = u ∧ (P σ).run r = (P σ.opp).run r') ∨
      ∃ r ∈ Icc y₁ 1, ∃ r' ∈ Icc y₂ 1, ψ σ r = t ∧ ψ σ.opp r' = u ∧ (W σ).run r = (W σ.opp).run r' := by
  have hsP := h.lid.weak.simple
  have hsW := h.wW.simple
  have caseW : ∀ r ∈ Icc (N σ) 1, ∀ r' ∈ I, (W σ).run r = (W σ.opp).run r' → r ∈ Icc y₁ 1 ∧ r' ∈ Icc y₂ 1 := fun r hr r' hr' e => by
    have hrI := (h.T₂ σ).inI hr
    have h1 := hmin r hr ((con_iff σ _).2 ⟨run_mem _ hrI, e ▸ run_mem _ hr'⟩)
    exact ⟨⟨h1, hr.2⟩, (h.wW.clock σ ((h.T₂ σ).inI hy₁) hrI hy₂ hr' hyy e).1 h1, hr'.2⟩
  have tO : (∃ r ∈ I, χ σ.opp r = u) ∨ ∃ r ∈ I, ψ σ.opp r = u := by
    have h1 := (h.T₁ σ.opp).surj (r := u)
    have h2 := (h.T₂ σ.opp).surj (r := u)
    rw [h.M1] at h1; rw [h.N0] at h2
    exact (le_total u (a σ.opp)).imp (fun h3 => h1 ⟨hu.1, h3⟩) fun h3 => h2 ⟨h3, hu.2⟩
  have tS : (∃ r ∈ Icc 0 (M σ), χ σ r = t) ∨ ∃ r ∈ Icc (N σ) 1, ψ σ r = t :=
    (le_total t (a σ)).imp (fun h3 => (h.T₁ σ).surj ⟨ht.1, h3⟩) fun h3 => (h.T₂ σ).surj ⟨h3, ht.2⟩
  rcases tS with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ <;> rcases tO with ⟨r', hr', rfl⟩ | ⟨r', hr', rfl⟩
  · left
    rw [h.runP hr, h.runP (h.oM hr')] at e
    have hrI := (h.T₁ σ).inI hr
    have hrl : r ≤ l' := not_lt.1 fun h1 => by
      refine edge_free hsP h.lid.weak.order h.lid.disk (s := σ) (w := (P σ).run r) ?_ ((con_iff σ _).2 ⟨run_mem _ hrI, e ▸ run_mem _ hr'⟩)
      rw [h.lid.edgeS]; exact ⟨r, ⟨h1, hr.2.trans_lt h.M1'⟩, rfl⟩
    exact ⟨r, ⟨hr.1, hrl⟩, r', ⟨hr'.1, (h.lid.weak.clock σ hrI h.lI hr' h.oI e h.lid.meet).1 hrl⟩, rfl, rfl, e⟩
  · right
    rw [h.runP hr, h.runW (h.oN hr')] at e
    have hrI := (h.T₁ σ).inI hr
    have h1 : (P σ).run r ∈ P.closed ∩ W.closed := ⟨Or.inr (rim_of (run_mem _ hrI)), e ▸ Or.inr (rim_of (run_mem _ hr'))⟩
    rw [← h.interP] at h1
    have h2 := ((mem_run_Icc (hsP σ) ((h.T₁ σ).hv) mem1 hrI).1 h1).1
    have h3 : r = M σ := le_antisymm hr.2 h2
    subst h3
    rw [h.seamPt] at e
    obtain ⟨h4, h5⟩ := caseW _ (h.T₂ σ).mL r' hr' e
    exact ⟨_, h4, r', h5, by rw [(h.T₂ σ).left, (h.T₁ σ).right], rfl, e⟩
  · exfalso
    rw [h.runW hr, h.runP (h.oM hr')] at e
    have h1 : r' = 1 := by
      by_contra h2
      exact h.offO r' ⟨hr'.1, hr'.2.lt_of_ne h2⟩ (e ▸ Or.inr (rim_of (run_mem _ ((h.T₂ σ).inI hr))))
    have h2 := h.seamPt σ.opp
    rw [h.M1, h.N0, h.startW] at h2
    rw [h1, h2] at e
    have := hsW σ ((h.T₂ σ).inI hr) mem0 e
    linarith [hr.1, h.N0']
  · right
    rw [h.runW hr, h.runW (h.oN hr')] at e
    obtain ⟨h4, h5⟩ := caseW _ hr r' hr' e
    exact ⟨_, h4, r', h5, rfl, rfl, e⟩

theorem trace_sub (s : Side) : (J s).trace ⊆ P.rim ∪ W.rim := by
  rintro _ ⟨t, ht, rfl⟩
  rcases (le_total t (a s)).imp (fun h1 => (h.T₁ s).surj ⟨ht.1, h1⟩) fun h1 => (h.T₂ s).surj ⟨h1, ht.2⟩ with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [h.runP hr]; exact Or.inl (rim_of (run_mem _ ((h.T₁ s).inI hr)))
  · rw [h.runW hr]; exact Or.inr (rim_of (run_mem _ ((h.T₂ s).inI hr)))

theorem south_off : north (-1) ∉ P.closed ∪ W.closed := fun h1 => south_out (h1.elim (fun h2 => h.subP h2) fun h2 => h.subW h2)

/-- **The complement of the union is connected.** -/
theorem conn : IsPreconnected (P.closed ∪ W.closed)ᶜ := by
  have key : ∀ x ∈ (P.closed ∪ W.closed)ᶜ, x ∈ connectedComponentIn (P.closed ∪ W.closed)ᶜ (north (-1)) := fun x hx => by
    refine jan_all h.lid.closed (band_closed W) ?_ h.south_off h.south_off hx ?_ ?_
    · rw [← h.interP]; exact conn_run _ _ _
    · exact h.lid.conn.subset_connectedComponentIn (fun h1 => h.south_off (Or.inl h1)) Subset.rfl fun h1 => hx (Or.inl h1)
    · exact h.cW.subset_connectedComponentIn (fun h1 => h.south_off (Or.inr h1)) Subset.rfl fun h1 => hx (Or.inr h1)
  rw [show (P.closed ∪ W.closed)ᶜ = connectedComponentIn (P.closed ∪ W.closed)ᶜ (north (-1)) from Subset.antisymm key (connectedComponentIn_subset _ _)]
  exact isPreconnected_connectedComponentIn

/-- The first contact of `W` after the seam. -/
theorem first : ∃ y₁ ∈ Icc (N σ) 1, ∃ y₂ ∈ I, (W σ).run y₁ = (W σ.opp).run y₂ ∧ ∀ r ∈ Icc (N σ) 1, (W σ).run r ∈ W.contacts → y₁ ≤ r := by
  have hcl : IsClosed W.contacts := (N9_8.isClosed_trace _).inter (N9_8.isClosed_trace _)
  have hK : IsCompact (Icc (N σ) 1 ∩ (W σ).run ⁻¹' W.contacts) := isCompact_Icc.inter_right (hcl.preimage (N17_2Window.continuous_run _))
  obtain ⟨y₁, ⟨h1, h2⟩, h3⟩ := hK.exists_isLeast ⟨1, (h.T₂ σ).mR, h.wW.finish_con⟩
  obtain ⟨y₂, h4, e⟩ := ((con_iff σ _).1 h2).2
  exact ⟨y₁, h1, y₂, h4, e.symm, fun r hr hr' => h3 ⟨hr, hr'⟩⟩

end Glu

end IGBlueprint.Lib.N64_5Fin
