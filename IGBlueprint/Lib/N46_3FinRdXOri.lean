import IGBlueprint.Lib.N46_3FinRdXTal
import IGBlueprint.Lib.N46_3FinRdXNrm
import IGBlueprint.Lib.N46_3FinRdXUpr
import IGBlueprint.Lib.N53_1FinHEnd
import IGBlueprint.Lib.N53_1FinHOrd

/-!
# Node 46.3, `ReadStep`: offsets and orientation of the two arms

`Fpt.low`: an arm which ends on the lower wall has the past on its left side. **`arms_of`**: the first arm ends on the lower wall, the second one on
the upper wall; both offsets are absolute.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N46_3Fin.RdX

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N46_3Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_7Fin (exists_walls)
open IGBlueprint.Lib.N53_1Fin (Tl Gl Hd hd_sub Up tl_inf)
open IGBlueprint.Lib.N62_8Fin (SideChart base half_base half_mono)

variable {p : Seed} {T : PlaneField} {A B : Passage} {d : InwardLift} {t : ℝ} {u : ℂ} {a b : OffRay} {O : Set ℂ} {θ : ℝ}

theorem edge_of {F : Fill (frontier O) a.u b.u} (hc : Continuous a.u) {α : ℝ → ℝ → ℝ} {o : ℝ} (hα : liftedSecants (Ioi 0) a.u α) (hl : ∀ s > 0, Lnj a.u s) :
    ∀ s > 0, Edge (psg a α o) O s := fun s hs => ⟨psg_arc hc hα hs (hl s hs), F.near s hs⟩

/-- **An arm on the lower wall** has the past on its left side. -/
theorem Fpt.low (P : Fpt A B d t u a b O) {x : Passage} (hx : Continuous x.pos) (hI : Ioi 0 ⊆ x.I) (hE : ∀ s > 0, Edge x O s)
    {a' c : Passage} (H : Gl p T θ a' c) (ha : a'.pos = A.pos) {t₀ : ℝ} (h0 : 0 < t₀) {σ : ℝ → ℝ} (Tb : Tl x.pos A.pos t₀ σ) : ∀ s > 0, Upp x O s 1 := by
  obtain ⟨M, hM⟩ := P.far
  -- late points are far to the right
  have hr : Tendsto (Complex.re ∘ x.pos) atTop atTop := tl_inf (a := ⟨x.pos⟩) P.str.la Tb
  obtain ⟨t₁, h1⟩ := ((hr.eventually_gt_atTop M).and (eventually_ge_atTop t₀)).exists_forall_of_atTop
  have ht1 : t₀ ≤ t₁ := (h1 t₁ le_rfl).2
  have T1 := Tb.later ht1
  rw [← ha] at T1
  have h01 : 0 < t₁ := h0.trans_le ht1
  obtain ⟨s, hs, r, Φ, L, α, ρ, S, -, l, y₀, G, R, hrR, -, -, U⟩ := line_chart H T1 (fun y hy => hI (h01.trans_le hy)) hx
  have hs0 : 0 < s := h01.trans hs
  refine upp_all P.pas.opn hE hs0 ?_
  have hr0 := S.pos
  -- near the point the open strip is in the past
  have hx0 : Φ 0 = x.pos s := by have := (S.mem 0 ⟨by linarith, hr0⟩).2; rwa [Complex.ofReal_zero, S.at_] at this
  have hsA : x.pos s ∈ range A.pos := by rw [Tb.eq s (ht1.trans hs.le)]; exact mem_range_self _
  have hsB : x.pos s ∈ downSet B.pos := by
    by_contra h
    obtain ⟨v, hv⟩ := hsA
    have h2 := P.sub (frontier_subset_closure (P.pas.fr ▸ .inl ⟨s, hs0.le, rfl⟩ : a.u s ∈ frontier O))
    have h3 : x.pos s ∉ upSet B.pos := by
      rw [← hv]
      intro h4
      have h5 := P.str.h1.2 h4
      exact (N29_5Fin.range_notMem_sides P.str.la v).1 h5
    have h4 : x.pos s ∈ range A.pos ∩ range B.pos := ⟨⟨v, hv⟩, N29_5Fin.mem_range_of_notMem P.str.lc h3 h⟩
    rw [P.apart] at h4; exact h4
  have hnb : ∀ᶠ w in 𝓝 (x.pos s), w ∈ downSet B.pos ∧ M < w.re :=
    Filter.Eventually.and (P.str.lc.sides.2.1.mem_nhds hsB) ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (h1 s hs.le).1)
  have hz0 : (0 : ℂ) ∈ base r := by simpa using N62_8Fin.mem_base (show (0 : ℝ) ∈ Ioo (-r) r from ⟨by linarith, hr0⟩)
  obtain ⟨r₂, h5, h6⟩ := Metric.mem_nhdsWithin_iff.1 ((S.cont 0 hz0).eventually (by rw [hx0]; exact hnb))
  obtain ⟨hL, -⟩ := exists_walls (l := l) H.la.line H.lc.line U.inc.1 U.inc.2.2
  have hup : ∀ z ∈ halfDisk r, Φ z ∈ upSet A.pos := fun z hz => by
    have hzR : z ∈ halfDisk R := half_mono hrR.le hz
    have h7 := U.seen.gm.up hzR
    have h8 : (y₀ : ℂ) + G z ∈ IGBlueprint.H := by
      show 0 < ((y₀ : ℂ) + G z).im
      have : 0 < (G z).im := h7
      simpa using this
    have h9 := hL.maps h8
    rw [U.seen.eq z (hd_sub hzR)] at h9
    obtain ⟨z₀, -, h10⟩ := U.inc.2.1
    have h11 := connectedComponentIn_subset _ _ (h10 ▸ h9)
    exact ha ▸ h11.1
  have hO : ∀ z ∈ halfDisk (min r r₂), Φ z ∈ O := fun z hz => by
    have hop : IsOpen (upSet A.pos ∩ downSet B.pos ∩ {w | M < w.re}) :=
      (P.str.la.sides.1.inter P.str.lc.sides.2.1).inter (isOpen_lt continuous_const Complex.continuous_re)
    have z1 : z ∈ halfDisk r := half_mono (min_le_left _ _) hz
    have h7 := h6 ⟨ball_subset_ball (min_le_right _ _) hz.2, half_base z1⟩
    refine P.pas.reg (mem_interior.2 ⟨_, fun v hv => hM v ⟨?_, ?_⟩ hv.2, hop, ⟨hup z z1, h7.1⟩, h7.2⟩)
    · exact fun h => disjoint_left.1 P.str.la.sides'.2.2.1 hv.1.1 h
    · exact fun h => disjoint_left.1 P.str.lc.sides'.2.2.1 h hv.1.2
  -- a point of the half disk in the past
  rcases (hE s hs0).two P.pas.opn (τ := 1) with h2 | h2
  · exact h2
  · have h2' : Upp x Oᶜ s Side.left.opp.sign := h2
    obtain ⟨r', h3, h4, h7⟩ := h2'.meets (hE s hs0).arc S
    have hm : 0 < min r' (min r r₂) := lt_min h3 (lt_min hr0 h5)
    have hz := N53_1Fin.hd_mid hm
    exact absurd (hO _ (half_mono (min_le_right _ _) hz)) (h7 _ (half_mono (min_le_left _ _) hz))

/-- The two arms with their secants, heights and sides. -/
structure Ams (p : Seed) (T : PlaneField) (a b : OffRay) (O : Set ℂ) (α β : ℝ → ℝ → ℝ) : Prop where
  sa : liftedSecants (Ioi 0) a.u α
  sb : liftedSecants (Ioi 0) b.u β
  la : ∀ t > 0, Lbk p T (psg a α (-(π / 2) * p.σ)) t
  lb : ∀ t > 0, Lbk p T (psg b β (-(3 * π / 2) * p.σ)) t
  up : ∀ t > 0, Upp (psg a α (-(π / 2) * p.σ)) O t 1
  na : ∀ s > 0, ∀ᶠ r in atTop, α s r = (a.u r - a.u s).arg
  nb : ∀ s > 0, ∀ᶠ r in atTop, β s r = (b.u r - b.u s).arg

theorem off_num {n : ℤ} {σ : ℝ} (hσ : 0 < σ) {x y : ℝ} (h : -(2 * π * σ * x) + n * (2 * π * σ) = -y * σ) (hxy : y - 2 * π * x = π ∨ y - 2 * π * x = -π) : False := by
  have hπ := Real.pi_pos
  have h1 : (2 * n + (y - 2 * π * x) / π) * (π * σ) = 0 := by field_simp; linarith
  have h2 : (2 * (n : ℝ) + (y - 2 * π * x) / π) = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (mul_pos hπ hσ).ne'
  rcases hxy with e | e
  · rw [e, div_self hπ.ne'] at h2
    have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h2
    omega
  · rw [e, neg_div, div_self hπ.ne'] at h2
    have : (2 * n - 1 : ℤ) = 0 := by exact_mod_cast (by linarith : (2 * (n : ℝ) - 1) = 0)
    omega

/-- **Offsets and orientation of the two arms.** -/
theorem arms_of (P : Fpt A B d t u a b O) (a1 : Ari a u) (a2 : Ari b u) (la : ∀ t > 0, Lnj a.u t) (hσ : 0 < p.σ)
    {a₁ c₁ a₂ c₂ : Passage} (H1 : Gl p T (π / 2) a₁ c₁) (H2 : Gl p T (3 * π / 2) a₂ c₂) (e1 : a₁.pos = A.pos) (e2 : a₂.pos = B.pos)
    (h1 : ∀ α, liftedSecants (Ioi 0) a.u α → ∃ n : ℤ, ∀ t > 0, Lbk p T (psg a α (-(period p.q / 4) + n * (2 * π * chi p.q))) t)
    (h2 : ∀ α, liftedSecants (Ioi 0) b.u α → ∃ n : ℤ, ∀ t > 0, Lbk p T (psg b α (-(3 * period p.q / 4) + n * (2 * π * chi p.q))) t) :
    ∃ α β, Ams p T a b O α β := by
  have ia : InjOn a.u (Ici 0) := P.pas.fa.inj
  have ib : InjOn b.u (Ici 0) := P.pas.fb.inj
  have hs : Ioi (0:ℝ) ⊆ Ici 0 := Ioi_subset_Ici_self
  obtain ⟨α, sα, nα⟩ := nrm_ex a1.cont (ia.mono hs) a1.inf
  obtain ⟨β, sβ, nβ⟩ := nrm_ex a2.cont (ib.mono hs) a2.inf
  obtain ⟨n, hn⟩ := h1 α sα
  obtain ⟨m, hm⟩ := h2 β sβ
  have hch : chi p.q = p.σ := rfl
  have hpe : period p.q = 2 * π * p.σ := rfl
  rw [hch, hpe] at hn hm
  obtain ⟨t₀, h0, σ, hT⟩ := tail_of P a1.cont ia a1.inf fun s hs => P.pas.fr ▸ .inl ⟨s, hs, rfl⟩
  obtain ⟨t₁, h0', σ', hT'⟩ := tail_of P a2.cont ib a2.inf fun s hs => P.pas.fr ▸ .inr ⟨s, hs, rfl⟩
  have Ta : Tl a.u A.pos t₀ σ := by
    refine hT.resolve_right fun hb => ?_
    have := off_line (b := psg a α _) H2 (by rw [e2]; exact hb) h0 subset_rfl a1.cont sα nα hn
    exact off_num (x := 1 / 4) hσ (by rw [← this]; show _ = -(2 * π * p.σ / 4) + _; ring) (.inl (by ring))
  have Tb : Tl b.u B.pos t₁ σ' := by
    refine hT'.resolve_left fun hb => ?_
    have := off_line (b := psg b β _) H1 (by rw [e1]; exact hb) h0' subset_rfl a2.cont sβ nβ hm
    exact off_num (x := 3 / 4) hσ (by rw [← this]; show _ = -(3 * (2 * π * p.σ) / 4) + _; ring) (.inr (by ring))
  have o1 := off_line (b := psg a α _) H1 (by rw [e1]; exact Ta) h0 subset_rfl a1.cont sα nα hn
  have o2 := off_line (b := psg b β _) H2 (by rw [e2]; exact Tb) h0' subset_rfl a2.cont sβ nβ hm
  have o1' : -(2 * π * p.σ / 4) + n * (2 * π * p.σ) = -(π / 2) * p.σ := o1
  have o2' : -(3 * (2 * π * p.σ) / 4) + m * (2 * π * p.σ) = -(3 * π / 2) * p.σ := o2
  rw [o1'] at hn
  rw [o2'] at hm
  exact ⟨α, β, sα, sβ, hn, hm, P.low (x := psg a α _) a1.cont subset_rfl (edge_of (F := P.pas.fa) a1.cont sα la) H1 e1 h0 Ta, nα, nβ⟩

end IGBlueprint.Lib.N46_3Fin.RdX
