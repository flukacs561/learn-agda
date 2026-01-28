-- Part I: Isomorphism

module PLFA.Isomorphism where

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; cong-app)
open Eq.≡-Reasoning
open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Nat.Properties using (+-comm)

-- An example of pattern-matched λ-expression.
data Bool : Set where
  true : Bool
  false : Bool

valami : ℕ → Bool
valami = λ{zero → true; (suc n) → false}

-- *Extensionality* means that two functions are equal if they agree on every point. We postulate extensionality, which is fine as it is known to be consistent with the theory Agda is based on.

_∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → (A → C)
(g ∘ f) x = g (f x)

postulate extensionality : ∀ {A B : Set} {f g : A → B} → (∀ (x : A) → f x ≡ g x) → f ≡ g

_+'_ : ℕ → ℕ → ℕ
m +' zero = m
m +' suc n = suc (m +' n)

same-app : ∀ (m n : ℕ) → m +' n ≡ m + n
same-app m n rewrite +-comm m n = helper m n
  where
    helper : ∀ (m n : ℕ) → m +' n ≡ n + m
    helper m zero = refl
    helper m (suc n) = cong suc (helper m n)

same : _+'_ ≡ _+_
same = extensionality (λ m → extensionality (λ n → same-app m n))

-- Let's take a closer look at this last expression. 
-- (λ m → extensionality (λ n → same-app m n)) : ∀ (m : ℕ) → m +_ ≡ m+'_
-- What this does is first assert that ∀ m : ℕ we have m +_ ≡ m +'_, and then, 
-- via extensionality we get _+_ ≡ _+'_.

-- Ez a extenzionalitás függőtípusos definíciója
postulate
  ∀-extensionality : ∀ {A : Set} {B : A → Set} {f g : ∀ (x : A) → B x} → (∀ (x : A) → f x ≡ g x) → f ≡ g

infix 0 _≃_

record _≃_ (A B : Set) : Set where
  field
    to :   A → B
    from : B → A
    from∘to : ∀ (a : A) → from (to a) ≡ a
    to∘from : ∀ (b : B) → to (from b) ≡ b
open _≃_

id : ∀ {A : Set} → A → A
id a = a

const : ∀ {A : Set} {B : A → Set} → (b : ∀ {a} → B a) → (a : A) → B a
const b a = b

≃-refl : ∀ {A : Set} → A ≃ A
≃-refl = record
  {
    to = id;
    from = id;
    from∘to = const refl;
    to∘from = const refl
  }

≃-sym : ∀ {A B : Set} → A ≃ B → B ≃ A
≃-sym A≃B = record 
  {
    to = from A≃B;
    from = to A≃B;
    from∘to = to∘from A≃B;
    to∘from = from∘to A≃B
  }

idempotent-id : ∀ {A : Set} → (id {A} ∘ id {A}) ≡ id {A}
idempotent-id = refl

import Relation.Binary.PropositionalEquality as Eq
open Eq using (_≡_; refl; cong; sym)
open Eq.≡-Reasoning using (begin_; step-≡-∣; step-≡-⟩; _∎)

≃-trans : ∀ {A B C : Set} → A ≃ B → B ≃ C → A ≃ C
≃-trans A≃B B≃C = record
  {
    to = (to B≃C) ∘ (to A≃B);
    from = (from A≃B) ∘ (from B≃C);
    -- from∘to B≃C : ∀ (b : B) → from (to b) ≡ b
    -- from∘to A≃B : ∀ (a : A) → form (to a) ≡ a
    -- ∀ (a : A) → ((from A≃B) ∘ (from B≃C) ∘ (to B≃C) ∘ (to A≃B)) a ≡ a
    from∘to = λ a → 
      begin (from A≃B ∘ from B≃C) ((to B≃C ∘ to A≃B) a)
      ≡⟨⟩ (from A≃B (from B≃C (to B≃C (to A≃B a))))
      ≡⟨ cong (from A≃B) (from∘to B≃C (to A≃B a)) ⟩ from A≃B (to A≃B a)
      ≡⟨ (from∘to A≃B a) ⟩ a ∎;
    to∘from = λ c →
      begin (to B≃C ∘ to A≃B) ((from A≃B ∘ from B≃C) c)
      ≡⟨⟩ to B≃C (to A≃B (from A≃B (from B≃C c)))
      ≡⟨ cong (to B≃C) (to∘from A≃B (from B≃C c)) ⟩ to B≃C (from B≃C c)
      ≡⟨ to∘from B≃C c ⟩ c ∎
  }

module ≃-Reasoning where

  infix 1 ≃-begin_
  infixr 2 _≃⟨_⟩_
  infix 3 _≃-∎

  ≃-begin_ : ∀ {A B : Set} → A ≃ B → A ≃ B
  ≃-begin A≃B = A≃B

  _≃⟨_⟩_ : ∀ (A : Set) {B C : Set} → A ≃ B → B ≃ C → A ≃ C
  _ ≃⟨ A≃B ⟩ B≃C = ≃-trans A≃B B≃C

  _≃-∎ : ∀ (A : Set) → A ≃ A
  A ≃-∎ = ≃-refl

open ≃-Reasoning

infix 0 _≲_
record _≲_ (A B : Set) : Set where
  field
    to      : A → B
    from    : B → A
    from∘to : ∀ (a : A) → from (to a) ≡ a

open _≲_

≲-refl : ∀ {A : Set} → A ≲ A
≲-refl = record
  {
    to = id;
    from = id;
    from∘to = const refl
  }

≲-trans : ∀ {A B C : Set} → A ≲ B → B ≲ C → A ≲ C
≲-trans A≲B B≲C = record
  {
    to = to B≲C ∘ to A≲B;
    from = from A≲B ∘ from B≲C;
    from∘to = λ a → 
      begin (from A≲B ∘ from B≲C) ((to B≲C ∘ to A≲B) a)
      ≡⟨⟩ (from A≲B (from B≲C (to B≲C (to A≲B a))))
      ≡⟨ cong (from A≲B) (from∘to B≲C (to A≲B a)) ⟩ from A≲B (to A≲B a)
      ≡⟨ (from∘to A≲B a) ⟩ a ∎
  }

≲-antisym : ∀ {A B : Set}
  → (A≲B : A ≲ B)
  → (B≲A : B ≲ A)
  → (to A≲B ≡ from B≲A)
  → (from A≲B ≡ to B≲A)
  ------------------------
  → A ≃ B
≲-antisym A≲B B≲A to≡from from≡to = record
  {
    to = to A≲B;
    from = from A≲B;
    from∘to = from∘to A≲B;
    to∘from = λ b → to A≲B (from A≲B b)
      ≡⟨ cong-app to≡from (from A≲B b) ⟩ from B≲A (from A≲B b)
      ≡⟨ cong (from B≲A) (cong-app from≡to b) ⟩ from B≲A (to B≲A b)
      ≡⟨ from∘to B≲A b ⟩ b ∎
  }

module ≲-Reasoning where

  infix  1 ≲-begin_
  infixr 2 _≲⟨_⟩_
  infix  3 _≲-∎

  ≲-begin_ : ∀ {A B : Set}
    → A ≲ B
      -----
    → A ≲ B
  ≲-begin A≲B = A≲B

  _≲⟨_⟩_ : ∀ (A : Set) {B C : Set}
    → A ≲ B
    → B ≲ C
      -----
    → A ≲ C
  A ≲⟨ A≲B ⟩ B≲C = ≲-trans A≲B B≲C

  _≲-∎ : ∀ (A : Set)
      -----
    → A ≲ A
  A ≲-∎ = ≲-refl

open ≲-Reasoning

-- Exercise `≃-implies-≲`
≃-implies-≲ : ∀ {A B : Set} → A ≃ B → A ≲ B
≃-implies-≲ A≃B = record
  {
    to = to A≃B;
    from = from A≃B;
    from∘to = from∘to A≃B
  }

-- Exercise `_⇔_`
record _⇔_ (A B : Set) : Set where
  field
    to   : A → B
    from : B → A

open _⇔_

⇔-refl : ∀ {A : Set} → A ⇔ A
⇔-refl = record
  {
    to = id;
    from = id
  }

⇔-sym : ∀ {A B : Set} → A ⇔ B → B ⇔ A
⇔-sym A⇔B = record
  {
    to = from A⇔B;
    from = to A⇔B
  }

⇔-trans : ∀ {A B C : Set} → A ⇔ B → B ⇔ C → A ⇔ C
⇔-trans A⇔B B⇔C = record
  {
    to = to B⇔C ∘ to A⇔B;
    from = from A⇔B ∘ from B⇔C
  }

-- Exercise `Bin-embedding`
import PLFA.Bin as Bin

bin-embedding : ℕ ≲ Bin.Bin
bin-embedding = record
  {
    to = Bin.to;
    from = Bin.from;
    from∘to = Bin.from∘to
  }
