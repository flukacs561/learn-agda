-- Part I: Relations
module PLFA.Relations where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-comm; +-identityʳ; *-comm)

open import PLFA.Bin using (Bin; ⟨⟩; _O; _I; inc; to; from)

-- Defining relations
data _≤_ : ℕ → ℕ → Set where
  z≤n : ∀ {n : ℕ} → zero ≤ n
  s≤s : ∀ {m n : ℕ} → m ≤ n → suc m ≤ suc n

_ : 2 ≤ 4
_ = s≤s (s≤s z≤n)

-- Agda can infer an explicit term based on an implicit one. That is, it knows that `m` is there _implicitly_, and so can be used as an _explicit_ argument to `+-identity-ˡ`.
+-identityʳ' : ∀ {m : ℕ} → m + zero ≡ m
+-identityʳ' = +-identityʳ _

-- Precedence:
infix 4 _≤_

-- Inversion
-- This is crazy stuff...
inv-s≤s : ∀ {m n : ℕ} → suc m ≤ suc n → m ≤ n
inv-s≤s (s≤s m≤n) = m≤n

n≤z : ∀ {m : ℕ} → m ≤ zero → m ≡ zero
n≤z z≤n = refl

-- Properties of relations
-- - reflexive
-- - symmetric
-- - anti-symmetric
-- - total

-- The relation `≤` is reflexive, antisymmetric transitive and total
≤-refl : ∀ {n : ℕ} → n ≤ n
≤-refl {zero} = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {m n p : ℕ} → m ≤ n → n ≤ p → m ≤ p
≤-trans z≤n _ = z≤n
≤-trans (s≤s m≤n) (s≤s n≤p) = s≤s (≤-trans m≤n n≤p)

≤-antisym : ∀ {m n : ℕ} → m ≤ n → n ≤ m → m ≡ n
≤-antisym z≤n z≤n = refl
≤-antisym (s≤s m≤n) (s≤s n≤m) = cong suc (≤-antisym m≤n n≤m)

-- Showing that it is total is a bit trickier, so we do something that is _almost_ the same.
data Total (m n : ℕ) : Set where
  forward : m ≤ n → Total m n
  flipped : n ≤ m → Total m n

≤-total : ∀ (m n : ℕ) → Total m n
≤-total zero n = forward z≤n
≤-total (suc m) zero = flipped z≤n
≤-total (suc m) (suc n) with ≤-total m n
...                        | forward m≤n = forward (s≤s m≤n)
...                        | flipped n≤m = flipped (s≤s n≤m)

-- Monotonicity
+-monoʳ-≤ : ∀ (n p q : ℕ) → p ≤ q → n + p ≤ n + q
+-monoʳ-≤ zero p q p≤q = p≤q
+-monoʳ-≤ (suc n) p q p≤q = s≤s (+-monoʳ-≤ n p q p≤q)

+-monoˡ-≤ : ∀ (m n p : ℕ) → m ≤ n → m + p ≤ n + p
+-monoˡ-≤ m n p m≤n rewrite +-comm m p | +-comm n p = (+-monoʳ-≤ p m n m≤n)

+-mono-≤ : ∀ (m n p q : ℕ) → m ≤ n → p ≤ q → m + p ≤ n + q
+-mono-≤ m n p q m≤n p≤q = ≤-trans (+-monoˡ-≤ m n p m≤n) (+-monoʳ-≤ n p q p≤q)

-- Exercie `*-mono-≤`
*-mono-r-≤ : ∀ (n p q : ℕ) → p ≤ q → n * p ≤ n * q
*-mono-r-≤ zero p q p≤q = z≤n
*-mono-r-≤ (suc n) p q p≤q = +-mono-≤ p q (n * p) (n * q) p≤q (*-mono-r-≤ n p q p≤q)

*-mono-l-≤ : ∀ (m n p : ℕ) → m ≤ n → m * p ≤ n * p
*-mono-l-≤ m n p m≤n rewrite *-comm m p | *-comm n p = *-mono-r-≤ p m n m≤n

-- p ≤ q (bal monotonitás) m * p ≤ m * q 
-- m ≤ n (jobb monotonitás) m * q ≤ n * q
---------------------------------------------
--       (tranzitivitás) m * p ≤ n * q
*-mono-≤ : ∀ (m n p q : ℕ) → m ≤ n → p ≤ q → m * p ≤ n * q
*-mono-≤ m n p q m≤n p≤q = ≤-trans (*-mono-l-≤ m n p m≤n) (*-mono-r-≤ n p q p≤q)

-- Strict inequality
data _<_ : ℕ → ℕ → Set where
  z<s : ∀ {n : ℕ} → zero < suc n
  s<s : ∀ {m n : ℕ} → m < n → suc m < suc n

-- Exercise `<-trans`
<-trans : ∀ (m n p : ℕ) → m < n → n < p → m < p
<-trans zero (suc n) (suc p) z<s n<p = z<s
<-trans (suc m) (suc n) (suc p) (s<s m<n) (s<s n<p) = s<s (<-trans m n p m<n n<p)

-- Exercise `trichotomy`
-- Ez a feladat nem annyira sikerült
data _>_ : ℕ → ℕ → Set where
  _>'_ : ∀ (m n : ℕ) → n < m → m > n

data Tricho (m n : ℕ) : Set where
  fwd : m < n → Tricho m n
  bwd : n < m → Tricho m n
  eql : m ≡ n → Tricho m n

trichotomy : ∀ (m n : ℕ) → Tricho m n
trichotomy zero zero = eql refl
trichotomy zero (suc n) = fwd z<s
trichotomy (suc m) zero = bwd z<s
trichotomy (suc m) (suc n) with (trichotomy m n)
...                           | fwd m<n = fwd (s<s m<n)
...                           | bwd n<m = bwd (s<s n<m)
...                           | eql m≡n = eql (cong suc m≡n)

-- Exercise `+-mono-<`
+-mono-<-l : ∀ (m n p : ℕ) → m < n → (p + m) < (p + n)
+-mono-<-l m n zero m<n = m<n
+-mono-<-l m n (suc p) m<n = s<s (+-mono-<-l m n p m<n)

+-mono-<-r : ∀ (m n p : ℕ) → m < n → (m + p) < (n + p)
+-mono-<-r m n p m<n rewrite +-comm m p | +-comm n p = +-mono-<-l m n p m<n

+-mono-< : ∀ (m n p q : ℕ) → m < n → p < q → (m + p) < (n + q)
--                                     (m + p) < (n + p)   (n + p) < (n + q)
+-mono-< m n p q m<n p<q = <-trans _ _ _ (+-mono-<-r m n p m<n) (+-mono-<-l p q n p<q)

-- Exercise `≤→<, <→≤`
≤→< : ∀ (m n : ℕ) → suc m ≤ n → m < n
≤→< zero (suc n) sm≤n = z<s
≤→< (suc m) (suc n) (s≤s sm≤n) = s<s (≤→< m n sm≤n)

<→≤ : ∀ (m n : ℕ) → m < n → suc m ≤ n
<→≤ zero (suc n) m<n = s≤s z≤n
<→≤ (suc m) (suc n) (s<s m<n) = s≤s (<→≤ m n m<n)

-- Even and Odd
data even : ℕ → Set
data odd : ℕ → Set

data even where
  zero : even zero
  suc : ∀ {n : ℕ} → odd n → even (suc n)

data odd where
  suc : ∀ {n : ℕ} → even n → odd (suc n)

-- These are mutually recursive functions.
e+e≡e : ∀ {m n : ℕ} → even m → even n → even (m + n)
o+e≡o : ∀ {m n : ℕ} → odd m → even n → odd (m + n)

e+e≡e zero n = n
e+e≡e (suc m) n = suc (o+e≡o m n)

o+e≡o (suc m) n = suc (e+e≡e m n)

e+o≡o : ∀ {m n : ℕ} → even m → odd n → odd (m + n)
e+o≡o {m} {n} em on rewrite +-comm m n = o+e≡o on em

-- Exercise `o+o≡e`
o+o≡e : ∀ {m n : ℕ} → odd m → odd n → even (m + n)
o+o≡e (suc em) on = suc (e+o≡o em on)

-- Exercise `Bin-predicates`
-- I couldn't solve this, and also couldn't find a solution on the internet.
data One : Bin → Set where
  one : One (⟨⟩ I)
  app-zero : ∀ (b : Bin) → One b → One (b O)
  app-one : ∀ (b : Bin) → One b → One (b I)

data Can : Bin → Set where
  can-zero : Can ⟨⟩
  one-is-can : ∀ (b : Bin) → One b → Can b

one-inc : ∀ (b : Bin) → One b → One (inc b)
one-inc (b O) (app-zero b one-b) = app-one b one-b
one-inc (b I) one = app-zero (inc ⟨⟩) one
one-inc (b I) (app-one b one-b) = app-zero (inc b) (one-inc b one-b)

can-inc' : ∀ (b : Bin) → Can b → Can (inc b)
can-inc' ⟨⟩ can-zero = one-is-can _ one
can-inc' b (one-is-can b one-b) = one-is-can (inc b) (one-inc b one-b)

can-inc : ∀ (b : Bin) → Can b → Can (inc b)
can-inc ⟨⟩ _ = one-is-can (inc ⟨⟩) one
can-inc (b O) (one-is-can (b O) (app-zero b one-b)) = one-is-can (inc (b O)) (app-one b one-b)
can-inc (b I) (one-is-can (⟨⟩ I) one) = one-is-can (inc (b I)) (app-zero (inc b) one)
can-inc (b I) (one-is-can (b I) (app-one b one-b)) = one-is-can (inc (b I)) (app-zero (inc b) (one-inc b one-b))

can-to : ∀ (n : ℕ) → Can (to n)
can-to zero = can-zero
can-to (suc n) = can-inc (to n) (can-to n)

open Eq.≡-Reasoning using (begin_; step-≡-∣; step-≡-⟩; _∎)

-- times-two-adds-O : ∀ (n : ℕ) → to ((suc n) * 2) ≡ (to (suc n)) O
-- times-two-adds-O zero = refl
-- times-two-adds-O (suc n) = begin to ((suc (suc n)) * 2)
--   ≡⟨⟩ to (2 + ((suc n) * 2))
--   ≡⟨⟩ inc (to (1 + ((suc n) * 2)))
--   ≡⟨⟩ inc (inc (to ((suc n) * 2)))
--   ≡⟨ cong (λ x → inc (inc x)) (times-two-adds-O n) ⟩ inc (inc ((to (suc n)) O))
--   ≡⟨⟩ inc ((to (suc n)) I)
--   ≡⟨⟩ (inc (to (suc n))) O
--   ≡⟨⟩ refl

times-two-adds-O : ∀ (n : ℕ) → to ((suc n) * 2) ≡ (to (suc n)) O
times-two-adds-O zero = refl
times-two-adds-O (suc n) = begin to ((suc (suc n)) * 2)
  ≡⟨ cong (λ x → inc (inc x)) (times-two-adds-O n) ⟩ inc (inc ((to (suc n)) O)) ≡⟨⟩ refl

dec : ∀ (b : Bin) → One b → Bin
dec (⟨⟩ I) one = ⟨⟩
dec (b O) (app-zero b one-b) = (dec b one-b) I
dec (b I) (app-one b one-b) = (b O)

postulate inc-dec-is-id : ∀ (b : Bin) → (one-b : One b) → (inc (dec b one-b)) ≡ b
-- inc-dec-is-id : ∀ (b : Bin) → (one-b : One b) → (inc (dec b one-b)) ≡ b
-- inc-dec-is-id (b O) (app-zero b one-b) = begin inc (dec (b O) (app-zero b one-b))
--   ≡⟨⟩ inc ((dec b one-b) I)
--   ≡⟨⟩ (inc (dec b one-b)) O
--   ≡⟨ cong _O (inc-dec-is-id b one-b) ⟩ b O ∎
-- inc-dec-is-id (⟨⟩ I) one = refl
-- inc-dec-is-id (b I) (app-one b one-b) = refl

inc-is-suc : ∀ (b : Bin) → (from (inc b)) ≡ (suc (from b))
inc-is-suc ⟨⟩ = refl
inc-is-suc (b O) = begin from (inc (b O))
  ≡⟨⟩ from (b I)
  ≡⟨⟩ ((from b) * 2) + 1
  ≡⟨ +-comm ((from b) * 2) 1 ⟩ 1 + ((from b) * 2)
  ≡⟨⟩ suc ((from b) * 2)
  ≡⟨⟩ suc (from (b O)) ∎
inc-is-suc (b I) = begin from (inc (b I))
  ≡⟨⟩ from ((inc b) O)
  ≡⟨⟩ (from (inc b)) * 2
  ≡⟨ cong (_* 2) (inc-is-suc b) ⟩ (suc (from b)) * 2
  ≡⟨⟩ 2 + ((from b) * 2)
  ≡⟨⟩ 2 + (from (b O))
  ≡⟨ cong suc (Eq.sym (inc-is-suc (b O))) ⟩ suc (from (b I)) ∎

-- Arra van szükségünk, hogy ha One b, akkor (to b) ≡ suc n 

can-from-id : ∀ (b : Bin) → Can b → to (from b) ≡ b
can-from-id ⟨⟩ can-zero = refl
can-from-id (⟨⟩ I) (one-is-can (⟨⟩ I) one) = refl
can-from-id (b O) (one-is-can (b O) (app-zero b one-b)) = begin to (from (b O))
  ≡⟨⟩ to ((from b) * 2)
  ≡⟨ cong (λ x → to ((from x) * 2)) (Eq.sym (inc-dec-is-id b one-b)) ⟩ to ((from (inc (dec b one-b))) * 2)
  ≡⟨ cong (λ x → to (x * 2)) (inc-is-suc (dec b one-b)) ⟩ to ((suc (from (dec b one-b))) * 2)
  ≡⟨ times-two-adds-O (from (dec b one-b)) ⟩ (to (suc (from (dec b one-b)))) O
  ≡⟨ cong (λ x → (to x) O) (Eq.sym (inc-is-suc (dec b one-b))) ⟩ (to (from (inc (dec b one-b)))) O
  ≡⟨ cong (λ x → (to (from x)) O) (inc-dec-is-id b one-b) ⟩ (to (from b)) O
  ≡⟨ cong _O (can-from-id b (one-is-can b one-b)) ⟩ b O ∎
can-from-id (b I) (one-is-can (b I) (app-one b one-b)) = begin to (from (b I))
  ≡⟨⟩ to (from (inc (b O)))
  ≡⟨ cong to (inc-is-suc (b O)) ⟩ to (suc (from (b O)))
  ≡⟨⟩ inc (to (from (b O)))
  ≡⟨⟩ inc (to ((from b) * 2))
  ≡⟨ cong (λ x → inc (to ((from x) * 2))) (Eq.sym (inc-dec-is-id b one-b)) ⟩ inc (to (((from (inc (dec b one-b)))) * 2))
  ≡⟨ cong (λ x → inc (to (x * 2))) (inc-is-suc (dec b one-b)) ⟩ inc (to (((suc (from (dec b one-b)))) * 2))
  ≡⟨ cong inc (times-two-adds-O (from (dec b one-b))) ⟩ inc ((to (suc (from (dec b one-b)))) O)
  ≡⟨ cong (λ x → inc ((to x) O)) (Eq.sym (inc-is-suc (dec b one-b))) ⟩ inc ((to (from (inc (dec b one-b)))) O)
  ≡⟨ cong (λ x → inc ((to (from x)) O)) (inc-dec-is-id b one-b) ⟩ inc ((to (from b)) O)
  ≡⟨ cong (λ x → inc (x O)) (can-from-id b (one-is-can b one-b)) ⟩ inc (b O) ∎
