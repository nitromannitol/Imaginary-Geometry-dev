import IGBlueprint.Lib.N53_1FinWRul
import IGBlueprint.Lib.N29_13FinCtc

/-!
# Node 53.1, landing of the arms: one passage for two conic lines

`Jnt`: at each time a flow path is followed by one ordinary ray which obeys the exact rule 27.5 with both conic lines at the
same time. `ae_jnt`: this holds for almost every conic field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N53_1Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin IGBlueprint.Lib.N29_13Fin

variable {p : Seed} {S : ℝ → PlaneField → Ray} {Φ : WPField p.r → PlaneRay} {F : WPField (sd p.q).r → PlaneRay}

/-- The passage of a conic line. -/
abbrev Ml (p : Seed) (S : ℝ → PlaneField → Ray) (H : PlaneField) (α : ℝ) (m : ℤ) : Passage := Passage.fromRay ⊤ 0 (S α H) p α m

/-- The exact rule between two passages, for some reference field. -/
def Lr (k : ℝ) (a c : Passage) (s t : ℝ) : Prop := ∃ (O : Window) (T : Fld O), LocalRule k (fun _ => univ) T a c s t

/-- One passage along the path which obeys the rule with two lines. -/
structure Jt (p : Seed) (S : ℝ → PlaneField → Ray) (φ : ℝ) (H : PlaneField) (α₁ α₂ : ℝ) (m₁ m₂ : ℤ) (u : ℝ → ℂ) (t : ℝ)
    (c : Passage) (v : ℝ) : Prop where
  path : IsPath c
  off : c.offset = -φ * p.σ
  fresh : c.fresh v
  germ : Germ (ex u) c.pos t v
  one : ∀ s, lf p S H α₁ m₁ s = u t → Lr p.q (Ml p S H α₁ m₁) c s v
  two : ∀ s, lf p S H α₂ m₂ s = u t → Lr p.q (Ml p S H α₂ m₂) c s v

/-- The rays of the disc of a label with the rule for both lines. -/
structure Hl (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (S : ℝ → PlaneField → Ray) (φ : ℝ) (H : PlaneField) (α₁ α₂ : ℝ) (m₁ m₂ : ℤ)
    (L : Lab) (f : Fld (wd L)) (δ : ℕ → Ray) : Prop where
  field : restrictField L.win f = L.sh.field L.win p H
  pd : ∀ n, rs n ∈ points (wd L) → Pd hk hG φ (rs n) f (δ n)
  one : Lrl p S φ α₁ m₁ H L δ
  two : Lrl p S φ α₂ m₂ H L δ

theorem ae_hl (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hΦ : PlaneVersion p Φ)
    (hS : ∀ α, Smp p Φ α (S α)) (φ α₁ α₂ : ℝ) (m₁ m₂ : ℤ) :
    ∀ᵐ H ∂plaw p, ∀ L : Lab, L.ok ⊤ → ∃ f δ, Hl hk hG S φ H α₁ α₂ m₁ m₂ L f δ := by
  classical
  refine ae_all_iff.2 fun L => ?_
  by_cases hL : L.ok ⊤
  swap
  · exact ae_of_all _ fun _ h => absurd h hL
  obtain ⟨W, mW, J, X, Y, h1, h2, h3, h4, h5⟩ := exists_chain hp hk.2 hS
    {(L, φ), (L, α₁ + m₁ * p.r / p.σ), (L, α₂ + m₂ * p.r / p.σ)} (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> exact hL)
  have o := h5 (L, φ) (by simp)
  have o1 := h5 (L, α₁ + m₁ * p.r / p.σ) (by simp)
  have o2 := h5 (L, α₂ + m₂ * p.r / p.σ) (by simp)
  have a0 : ∀ᵐ e ∂J, restrictField L.win (Y (L, φ) e).1 = L.sh.field L.win p (X e) := by
    obtain ⟨Λ, C, -⟩ := id o
    exact C.field
  have a1 := over_pd hk hG hL o
  have rl : ∀ (α : ℝ) (m : ℤ), Over p S (α + m * p.r / p.σ) J X L (Y (L, α + m * p.r / p.σ)) →
      ∀ᵐ e ∂J, Lrl p S φ α m (X e) L (raysOf (Y (L, φ) e)) := fun α m o' => by
    rcases lt_or_ge p.ρ (avoid p.q) with hav | hav
    · exact below_rule hp hk hS hav hL rfl o o'
    · exact above_rule hp hk hΦ hS hav hL o α m
  filter_upwards [h4 _ (a0.and (a1.and ((rl α₁ m₁ o1).and (rl α₂ m₂ o2))))] with H ⟨e, hX, b0, b1, b2, b3⟩ _
  subst hX
  exact ⟨_, _, b0, fun n hn => by have := b1 n; rwa [zs_eq hn] at this, b2, b3⟩

/-- **One passage for both lines**, for almost every conic field. -/
theorem ae_jnt (hp : p.good) (hk : flowing p.q) (hG : PlaneGraph (sd p.q)) (hΦ : PlaneVersion p Φ)
    (hS : ∀ α, Smp p Φ α (S α)) (φ : ℝ) (w : ℂ) (α₁ α₂ : ℝ) (m₁ m₂ : ℤ) :
    ∀ᵐ H ∂plaw p, ∀ (u : ℝ → ℂ) (t : ℝ), Fl hk hG F φ w p H u t → ∃ c v, Jt p S φ H α₁ α₂ m₁ m₂ u t c v := by
  filter_upwards [ae_hl hp hk hG hΦ hS φ α₁ α₂ m₁ m₂, (hS α₁).seq, ae_con hp hk.2 hΦ α₁, (hS α₂).seq, ae_con hp hk.2 hΦ α₂]
    with H h1 ⟨i₁, hi₁⟩ hn₁ ⟨i₂, hi₂⟩ hn₂ u t hu
  obtain ⟨L, g, -, -, -, hL, hg, hfit, hx, hlog, -, -, -⟩ := id hu
  obtain ⟨f, δ, hh⟩ := h1 L hL
  set x := Complex.exp (u t) with hxd
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 L.win.isOpen x hx
  obtain ⟨j, v, v', hv, hFr, hgm, hpast⟩ := hu.chart hL hg hfit hx hlog (half_pos hε)
  have hcl : closure (Metric.ball x (ε / 2)) ⊆ points L.win :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hεL)
  have hrd := hg.rd (j + 1)
  have hz : rs j ∈ points L.win := hcl (seed_mem (hrd.ridge) (t := v') hpast)
  have hz' : rs j ∈ points (wd L) := win_le hL hz
  have hN : fieldCongr (sd p.q).r (restrictField L.win f) (restrictField L.win g) := by
    rw [hh.field]; exact hfit
  have hpd := hh.pd j hz'
  obtain ⟨T, T', hvT, hTa, e, he⟩ := start_plane hpd hrd (win_le hL) hN hz (v := v) fun q hq =>
    hεL (Metric.ball_subset_ball (by linarith) (hpast q (hq.trans hv.le)))
  set c := Passage.fromRay (wd L) (rs j) (δ j) (.flow p.q 0 0) φ 0 with hc
  have hcI : ∀ q ≤ T', q ∈ c.I := fun q hq => low_alive hTa hq
  have he2 : ∀ r : Iic T, c.pos (e r) = ln F φ (rs j) g r := fun r => by
    rw [← he r]; exact hpd.fine.pos_eq (hcI _ (e r).2)
  set t' : ℝ := ((e ⟨v, hvT.le⟩ : Iic T') : ℝ) with ht'
  have htI : t' ∈ c.I := hcI _ (e ⟨v, hvT.le⟩).2
  have hg2 : Germ (ln F φ (rs j) g) c.pos v t' := germ_of_iso e he2 ⟨v, hvT.le⟩ hvT
  have hfc : c.fresh t' := fresh_of_fr hpd.fine.isPath htI (Fr.iso e he2 ⟨v, hvT.le⟩ hFr)
  have hcx : c.pos t' = x := by rw [hg2.pos, hgm.pos]
  have line : ∀ (α : ℝ) (m : ℤ) (i : ℤ), S α H = ((con Φ α H).addIndex i).sequence → Nice (con Φ α H) → Lrl p S φ α m H L δ →
      ∀ s, lf p S H α m s = u t → Lr p.q (Ml p S H α m) c s t' := by
    intro α m i hi hn hr s hs
    have hMp : (Ml p S H α m).pos = pos (con Φ α H) 0 := by
      show (Passage.fromRay ⊤ 0 (S α H) p α m).pos = _
      rw [hi]; exact funext hn.pos_eq
    have hex : ex (lf p S H α m) = pos (con Φ α H) 0 := by rw [lf_eq hn hi, ← prj_zero, prj_line hn]
    have hMx : (Ml p S H α m).pos s = x := by rw [hMp, ← hex, hxd, ← hs]; rfl
    have hsM : s ∈ (Ml p S H α m).I := by
      have : s ∈ N25_6Fin.Alive (around ⊤ 0) (S α H) := by rw [hi, hn.alive]; trivial
      exact this
    have hmk : L.sh.marked ⊤ (S α H) s m := by
      show L.sh.log (Ray.atPoint ⊤ 0 (S α H) s) = deck m (Ray.logPath (around ⊤ 0) (S α H) s)
      have h2 : Ray.atPoint ⊤ 0 (S α H) s = x := by
        rw [hi, N29_1.atPoint_sequence (logProps hn).toTipProps, ← hMx, hMp]
        exact (add_zero _).symm
      rw [h2, hlog, ← hs, N29_1.around_top_zero]; rfl
    have h3 := hr j s t' hsM
    rw [zs_eq hz'] at h3
    exact h3 hfc (hMx.trans hcx.symm) (by rw [hMx]; exact hx) hmk
  exact ⟨c, t', hpd.fine.isPath, by show -φ * p.σ - ((0 : ℤ) : ℝ) * _ = _; push_cast; ring, hfc, hgm.trans hg2,
    line α₁ m₁ i₁ hi₁ hn₁ hh.one, line α₂ m₂ i₂ hi₂ hn₂ hh.two⟩

end IGBlueprint.Lib.N53_1Fin
