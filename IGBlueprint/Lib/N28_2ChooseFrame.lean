import IGBlueprint.Lib.N28_2FreshSeen
import IGBlueprint.Lib.N27_5FixList
import IGBlueprint.Lib.N27_5DrawRows
import IGBlueprint.Lib.N27_5Realize
import IGBlueprint.Lib.N27_5HitBanks
import IGBlueprint.Lib.N27_5BankMain
import IGBlueprint.Lib.N27_5_RestrictSheet

/-! The two lists of helper sites of one observation. They are fixed for the true sample
and contain, for each listed disk, the sites at which the positive test is read. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N28_2

open IGBlueprint.Lib.N27_5
open IGBlueprint.Lib.N27_5 (Lab Draw)

/-- The listed disk with the given rational data. -/
def codeDisk (c : ℚ × ℚ × ℚ) : Window :=
  win (ball ((c.1 : ℂ) + (c.2.1 : ℂ) * Complex.I) (c.2.2 : ℝ))

theorem codeDisk_disk {c : ℚ × ℚ × ℚ} (hc : 0 < c.2.2) : Disk (codeDisk c) :=
  disk_win_ball _ (by exact_mod_cast hc)

theorem Listed.exists_code {D : Window} (hD : Listed D) :
    ∃ c : ℚ × ℚ × ℚ, 0 < c.2.2 ∧ D = codeDisk c := by
  obtain ⟨x, y, r, hr, he⟩ := hD
  refine ⟨(x, y, r), hr, TopologicalSpace.Opens.ext ?_⟩
  exact he.trans (points_win_ball _ _).symm

theorem exists_denseList {V : Window} (hV : (points V).Nonempty) :
    ∃ w : ℕ → ℂ, denseList V w := by
  haveI : Nonempty (points V) := hV.to_subtype
  refine ⟨fun n => (TopologicalSpace.denseSeq (points V) n : ℂ), ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (TopologicalSpace.denseSeq (points V) n).2
  · intro v hv
    have h := (TopologicalSpace.denseRange_denseSeq (points V)) ⟨v, hv⟩
    have h2 := image_closure_subset_closure_image (continuous_subtype_val (p := (· ∈ points V)))
      ⟨_, h, rfl⟩
    rwa [← range_comp] at h2

/-- Countably many lists in `V` and one dense list form one dense list. -/
theorem merge_lists {V : Window} {J : Type} [Countable J] {w₀ : ℕ → ℂ} (h₀ : denseList V w₀)
    (w : J → ℕ → ℂ) (hw : ∀ c j, w c j ∈ points V) :
    ∃ z : ℕ → ℂ, denseList V z ∧ ∀ c j, ∃ n, z n = w c j := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Option J)
  let g : Option J → ℕ → ℂ := fun o => o.elim w₀ w
  have hg : ∀ o j, ∃ n : ℕ, g (e n.unpair.1) n.unpair.2 = g o j := by
    intro o j
    obtain ⟨a, rfl⟩ := he o
    exact ⟨Nat.pair a j, by rw [Nat.unpair_pair]⟩
  refine ⟨fun n => g (e n.unpair.1) n.unpair.2, ⟨?_, ?_⟩, fun c j => hg (some c) j⟩
  · rintro _ ⟨n, rfl⟩
    change g (e n.unpair.1) n.unpair.2 ∈ points V
    cases e n.unpair.1 with
    | none => exact h₀.1 ⟨_, rfl⟩
    | some c => exact hw c _
  · refine h₀.2.trans (closure_mono ?_)
    rintro _ ⟨j, rfl⟩
    exact hg none j

theorem OnList.mono {R : N27_5.Test} {D : Window} {H : Fld D} {a : Passage} {s : ℝ}
    {w z : ℕ → ℂ} (h : OnList R H a s w) (hz : ∀ j, ∃ n, z n = w j) : OnList R H a s z := by
  obtain ⟨l, r, h1, h2, h3, h4, h5, j, h6, h7⟩ := h
  obtain ⟨n, hn⟩ := hz j
  exact ⟨l, r, h1, h2, h3, h4, h5, n, by rw [hn]; exact h6, by rw [hn]; exact h7⟩

theorem choose_frame {p : Seed} {R : N27_5.Test} (hp : p.good) (hk : p.q < 4)
    (hr : Sites p.q R) {O V : Window} {l : Sheet}
    (hV : Disk V) (hOV : insideCompactly O V) (hO : IsConnected (points O)) (hz : l.z = 0)
    (hl : ∃ N : Window, insideCompactly O N ∧ l.«over» N) (m : Fin 2 → ℤ) :
    ∃ (z : List2) (Q : Kernel (Fld V) Draw), (Frame.mk O V l m z Q).valid p ∧
      (Frame.mk O V l m z Q).Works p fun x _ y => (Frame.mk O V l m z Q).Copies p R x y := by
  have hf : flowing p.q := ⟨hp.1, hk⟩
  have hB : Banks p.q := banks hf
  haveI := N24_5.isProb_entrance hp
  obtain ⟨z₀, L⟩ := l
  obtain rfl : z₀ = 0 := hz
  set l : Sheet := ⟨0, L⟩ with hldef
  have hOVle : O ≤ V := subset_closure.trans hOV.2
  have hlO : l.«over» O := by
    obtain ⟨N, hN, h⟩ := hl
    exact over_mono h (subset_closure.trans hN.2)
  obtain ⟨S, hS, hval⟩ := plane_view hp
  set d : View (PlanePair p) := View.mk (.plane p.r) p l 0 (fun x => x.2.rep) S with hd
  have hdv : d.valid (entrance p) p.q O := hval O l rfl hlO
  have hVne : (points V).Nonempty := hO.nonempty.mono hOVle
  obtain ⟨w₀, hw₀⟩ := exists_denseList hVne
  -- one list for each listed disk
  let Fit : ℚ × ℚ × ℚ → Prop := fun c => 0 < c.2.2 ∧ insideCompactly (codeDisk c) O
  have hfix : ∀ (q : Fin 2) (c : ℚ × ℚ × ℚ), ∃ w : ℕ → ℂ, (∀ j, w j ∈ points V) ∧
      (Fit c → ∀ᵐ x ∂entrance p, ∀ s,
        N27_5.Visible R (restrictField (codeDisk c) (d.read O x)) (d.line x (m q)) s →
        OnList R (restrictField (codeDisk c) (d.read O x)) (d.line x (m q)) s w) := by
    intro q c
    by_cases hc : Fit c
    · obtain ⟨U, hU, hDU, hUO⟩ := buffer_disk (codeDisk_disk hc.1) hc.2
      obtain ⟨w, hw, -, -, h⟩ := fixList hf hr (entrance p) inferInstance O (codeDisk c) U
        (codeDisk_disk hc.1) hU hDU hUO d hdv (m q)
      exact ⟨w, fun j => hOVle (hUO.2 (subset_closure (hw.1 ⟨j, rfl⟩))), fun _ => h⟩
    · exact ⟨w₀, fun j => hw₀.1 ⟨j, rfl⟩, fun h => (hc h).elim⟩
  choose w hwV hwL using hfix
  have hmerge := fun q => merge_lists hw₀ (w q) (hwV q)
  choose z hzd hzw using hmerge
  -- the reserved helpers
  set θ : Fin 2 → ℝ := fun q => m q * p.r / p.σ with hθ
  obtain ⟨μ, Q, he⟩ := drawRows hf V hV z hzd θ
  have hμ : μ = (diskLaw0 V).compProd Q := he.2.2.1
  subst hμ
  refine ⟨z, Q, ⟨hV, hOV, hO, rfl, hl, hzd, he⟩, ?_⟩
  have hchi : chi p.q ≠ 0 := (chi_pos' hf).ne'
  have hoff : ∀ x q, -(d.line x (m q)).offset = θ q * chi p.q := by
    intro x q
    change -(-(0 : ℝ) * p.σ - (m q : ℝ) * p.r) = (m q : ℝ) * p.r / chi p.q * chi p.q
    rw [div_mul_cancel₀ _ hchi]
    ring
  have hsub : ∀ c, Fit c → codeDisk c ≤ O := fun c hc => subset_closure.trans hc.2.2
  have hin : ∀ c, Fit c → insideCompactly (codeDisk c) V := fun c hc =>
    ⟨hc.2.1, hc.2.2.trans hOVle⟩
  -- the banks along each listed disk
  have hhit : ∀ (q : Fin 2) (c : ℚ × ℚ × ℚ), ∃ A : Set (PlanePair p), ∃ B : Set (Fld V × Draw),
      (∀ᵐ x ∂entrance p, x ∈ A) ∧ (∀ᵐ f ∂diskLaw0 V, ∀ᵐ y ∂Q f, (f,y) ∈ B) ∧
      (Fit c → ∀ x ∈ A, ContinuousOn (d.line x (m q)).pos (d.line x (m q)).I ∧
        ∀ f y, (f,y) ∈ B →
          restrictField (codeDisk c) f = restrictField (codeDisk c) (d.read O x) →
          ∀ s, (d.line x (m q)).localArc s → (d.line x (m q)).pos s ∈ points (codeDisk c) →
            (∃ᶠ s' in 𝓝[<] s, (d.line x (m q)).fresh s' ∧
              d.l.marked d.b.U (d.γ x) s' (m q)) →
            Appears (codeDisk c) V (z q) y q (d.line x (m q)) s →
              HitCopy p.q V z θ y q (d.line x (m q)) s) := by
    intro q c
    by_cases hc : Fit c
    · obtain ⟨A, B, h1, h2, h3⟩ := hitBanks_near hf hB (entrance p) inferInstance hV
        ((hsub c hc).trans hOVle) (hsub c hc) d hdv (m q) he q
      exact ⟨A, B, h1, h2, fun _ => h3⟩
    · exact ⟨univ, univ, ae_of_all _ fun _ => mem_univ _,
        ae_of_all _ fun _ => ae_of_all _ fun _ => mem_univ _, fun h => (hc h).elim⟩
  choose A B hA hBf hAB using hhit
  have hreal : ∀ᵐ f ∂diskLaw0 V, ∀ (q : Fin 2) (c : ℚ × ℚ × ℚ), Fit c →
      ∀ a : Passage, ContinuousOn a.pos a.I → -a.offset = θ q * chi p.q →
        ∀ᵐ y ∂Q f, ∀ s, OnList R (restrictField (codeDisk c) f) a s (z q) →
          Appears (codeDisk c) V (z q) y q a s := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun c => ?_
    by_cases hc : Fit c
    · filter_upwards [realizeLists hf hr (codeDisk_disk hc.1) hV (hin c hc) he q] with f hf' _
      exact hf'
    · exact ae_of_all _ fun _ h => (hc h).elim
  have hlist : ∀ᵐ x ∂entrance p, ∀ (q : Fin 2) (c : ℚ × ℚ × ℚ), Fit c → ∀ s,
      N27_5.Visible R (restrictField (codeDisk c) (d.read O x)) (d.line x (m q)) s →
      OnList R (restrictField (codeDisk c) (d.read O x)) (d.line x (m q)) s (z q) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun c => ?_
    by_cases hc : Fit c
    · filter_upwards [hwL q c hc] with x hx _ s hs
      exact OnList.mono (hx s hs) (hzw q c)
    · exact ae_of_all _ fun _ h => (hc h).elim
  refine ⟨{x | PlaneReg p x ∧ (∀ i : ℤ, (x.1.addIndex i).aligned p x.2.rep →
      S x = (x.1.addIndex i).sequence) ∧ (∀ q c, x ∈ A q c) ∧
      ∀ (q : Fin 2) (c : ℚ × ℚ × ℚ), Fit c → ∀ s,
        N27_5.Visible R (restrictField (codeDisk c) (d.read O x)) (d.line x (m q)) s →
        OnList R (restrictField (codeDisk c) (d.read O x)) (d.line x (m q)) s (z q)}, ?_, ?_⟩
  · filter_upwards [plane_reg hp hk, hS, ae_all_iff.2 fun q => ae_all_iff.2 (hA q), hlist]
      with x h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 (hBf q), hreal] with f hfB hfR
  rintro x ⟨hxR, hxS, hxA, hxL⟩ hN
  have hNc : ∀ c, Fit c →
      restrictField (codeDisk c) f = restrictField (codeDisk c) (d.read O x) := by
    intro c hc
    rw [← N21_2.restrictField_trans (hsub c hc) hOVle f]
    exact congrArg (restrictField (codeDisk c)) hN
  have happ : ∀ᵐ y ∂Q f, ∀ (q : Fin 2) (c : ℚ × ℚ × ℚ), Fit c → ∀ s,
      OnList R (restrictField (codeDisk c) f) (d.line x (m q)) s (z q) →
        Appears (codeDisk c) V (z q) y q (d.line x (m q)) s := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun c => ?_
    by_cases hc : Fit c
    · filter_upwards [hfR q c hc (d.line x (m q)) (hAB q c hc x (hxA q c)).1 (hoff x q)]
        with y hy _
      exact hy
    · exact ae_of_all _ fun _ h => (hc h).elim
  filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 (hfB q), happ] with y hyB hyA
  intro i hi q D s hD hDO hfr hpos hvis
  obtain ⟨c, hc0, rfl⟩ := hD.exists_code
  have hc : Fit c := ⟨hc0, hDO⟩
  have hline : d.line x (m q) = strand p x i (m q) := by
    change Passage.fromRay ⊤ 0 (S x) p 0 (m q) = _
    rw [hxS i hi]
    rfl
  have hread : restrictField (codeDisk c) (d.read O x) = l.field (codeDisk c) p x.2.rep :=
    restrict_sheet (U := ⊤) l p hlO le_top (hsub c hc) x.2.rep
  have hvis' : N27_5.Visible R (restrictField (codeDisk c) (d.read O x)) (d.line x (m q)) s := by
    rw [hread, hline]
    exact hvis
  have hap := hyA q c hc s (by
    rw [hNc c hc]
    exact hxL q c hc s hvis')
  have hcopy := (hAB q c hc x (hxA q c)).2 f y (hyB q c) (hNc c hc) s
    (by rw [hline]; exact (hxR.strand i (m q)).2.2 s) ?_ ?_ hap
  · rw [hline] at hcopy
    exact hcopy
  · rw [hline, (hxR.strand i (m q)).2.1, ← hxR.point i s]
    exact hpos
  · refine hfr.mono fun s' h => ⟨by rw [hline]; exact h.1, ?_⟩
    change l.marked ⊤ (S x) s' (m q)
    rw [hxS i hi]
    exact h.2

end IGBlueprint.Lib.N28_2
